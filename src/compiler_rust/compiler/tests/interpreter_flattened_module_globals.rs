use simple_compiler::interpreter;
use simple_parser::Parser;
use std::collections::HashSet;
use std::fs;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

/// Serialize all interpreter evaluations in this test binary.
///
/// The interpreter's fault-detection counters (RECURSION_DEPTH,
/// INSTRUCTION_COUNT, TIMEOUT_EXCEEDED) are process-global atomics while the
/// rest of its state is thread-local. Under the default parallel test
/// harness, one test's `clear_interpreter_state()` zeroes the shared
/// recursion depth mid-flight for another test, whose RAII guards then
/// underflow it — every later `push_call_depth` fails as a phantom
/// StackOverflow (the reentrant/vmm in-suite flakes). Holding this lock for
/// the whole clear+evaluate span makes each test's reset-and-run atomic.
static INTERP_TEST_LOCK: Mutex<()> = Mutex::new(());

fn interp_lock() -> MutexGuard<'static, ()> {
    // A panicking test (failed assertion inside an evaluation) poisons the
    // lock; later tests must still run.
    INTERP_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn evaluate_loaded(main_path: &std::path::Path) -> i32 {
    let _serial = interp_lock();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.unwrap()
}

fn evaluate_unflattened_locked(main_path: &std::path::Path) -> i32 {
    let source = fs::read_to_string(main_path).unwrap();
    let module = Parser::new(&source).parse().unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.unwrap()
}

fn evaluate_unflattened(main_path: &std::path::Path) -> i32 {
    let _serial = interp_lock();
    evaluate_unflattened_locked(main_path)
}

fn evaluate_unflattened_clean(main_path: &std::path::Path) -> i32 {
    let _serial = interp_lock();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    evaluate_unflattened_locked(main_path)
}

#[test]
fn imported_functions_share_live_module_globals() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "static mut enabled = false\n\nfn enable():\n    enabled = true\n\nfn read() -> i32:\n    if enabled:\n        return 1\n    return 0\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    state.enable()\n    return state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 1);
}

#[test]
fn nested_write_survives_enclosing_frame_return() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var enabled = false\n\nfn reset():\n    enabled = false\n\nfn enable():\n    enabled = true\n\nfn reset_then_enable():\n    reset()\n    enable()\n\nfn read() -> i32:\n    if enabled:\n        return 1\n    return 0\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    state.reset_then_enable()\n    return state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 1);
}

#[test]
fn inner_write_survives_two_enclosing_frame_returns() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_value(next: i32):\n    value = next\n\nfn inner():\n    set_value(2)\n\nfn middle():\n    inner()\n\nfn outer() -> i32:\n    value = 1\n    middle()\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    return state.outer() * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 22);
}

#[test]
fn reentrant_cross_module_write_survives_enclosing_frame_return() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let bridge_path = dir.path().join("bridge.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "import bridge\n\nvar value = 0\n\nfn inner():\n    value = 2\n\nfn outer() -> i32:\n    value = 1\n    bridge.middle(inner)\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(bridge_path, "fn middle(callback: fn()):\n    callback()\n").unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    return state.outer() * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 22);
}

#[test]
fn reentrant_callback_refreshes_foreign_imported_array_before_mutation() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let bridge_path = dir.path().join("bridge.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var values: [i32] = []\n\nfn inner():\n    values.push(2)\n\nfn outer(middle: fn(fn())) -> i32:\n    values.clear()\n    values.push(1)\n    middle(inner)\n    return values.len()\n\nfn sum() -> i32:\n    var total = 0\n    for value in values:\n        total = total + value\n    return total\n",
    )
    .unwrap();
    fs::write(
        bridge_path,
        "use state.{values}\n\nfn middle(callback: fn()):\n    callback()\n    values.push(3)\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{outer, sum}\nuse bridge.{middle}\n\nfn main() -> i32:\n    return outer(middle) * 10 + sum()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 36);
}

#[test]
fn ownerless_nested_frame_relays_newer_global_write() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn inner():\n    value = 2\n\nfn outer() -> i32:\n    value = 1\n    fn wrapper():\n        inner()\n    wrapper()\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    return state.outer() * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 22);
}

#[test]
fn function_parameter_shadow_relays_newer_same_owner_global() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn inner():\n    value = 2\n\nfn wrapper(value: i32) -> i32:\n    inner()\n    return value\n\nfn outer() -> i32:\n    value = 1\n    wrapper(9)\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{outer, read}\n\nfn main() -> i32:\n    return outer() * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 22);
}

#[test]
fn imported_parallel_arena_reset_updates_defining_owner() {
    let dir = tempdir().unwrap();
    let decls_path = dir.path().join("decls.spl");
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        decls_path,
        "var decl_body: [[i32]] = []\n\nfn seed_old():\n    decl_body.clear()\n    decl_body.push([199])\n\nfn first_index() -> i32:\n    return decl_body[0][0]\n",
    )
    .unwrap();
    fs::write(
        state_path,
        "use decls.{decl_body}\n\nvar stmt_tag: [i32] = []\n\nfn seed_old():\n    stmt_tag.clear()\n    var i = 0\n    while i < 200:\n        stmt_tag.push(i)\n        i = i + 1\n\nfn reset_and_build():\n    stmt_tag.clear()\n    stmt_tag.push(7)\n    decl_body.clear()\n    decl_body.push([0])\n\nfn first_tag() -> i32:\n    return stmt_tag[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import decls\nimport state\n\nfn main() -> i32:\n    decls.seed_old()\n    state.seed_old()\n    state.reset_and_build()\n    return decls.first_index() * 10 + state.first_tag()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 7);
}

#[test]
fn unflattened_transitive_alias_sees_growing_global_array() {
    let dir = tempdir().unwrap();
    let arena_path = dir.path().join("arena.spl");
    let facade_path = dir.path().join("facade.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        arena_path,
        "var values: [i32] = []\n\nfn push_value(value: i32):\n    values.push(value)\n",
    )
    .unwrap();
    fs::write(
        facade_path,
        "use arena.{values as imported_values, push_value}\n\nfn push_then_read(value: i32) -> i32:\n    push_value(value)\n    return imported_values[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import facade\n\nfn main() -> i32:\n    return facade.push_then_read(41)\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 41);
}

#[test]
fn flattened_functions_share_growing_module_global_arrays() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var values: [i32] = []\n\nfn push_value(value: i32):\n    values.push(value)\n\nfn read_value(index: i32) -> i32:\n    return values[index]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{push_value, read_value}\n\nfn main() -> i32:\n    push_value(17)\n    return read_value(0)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 17);
}

#[test]
fn flattened_transitive_import_sees_growing_global_array() {
    let dir = tempdir().unwrap();
    let arena_path = dir.path().join("arena.spl");
    let facade_path = dir.path().join("facade.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        arena_path,
        "var values: [i32] = []\n\nfn push_value(value: i32):\n    values.push(value)\n",
    )
    .unwrap();
    fs::write(
        facade_path,
        "use arena.{values, push_value}\n\nfn push_then_read(value: i32) -> i32:\n    push_value(value)\n    return values[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use facade.{push_then_read}\n\nfn main() -> i32:\n    return push_then_read(17)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 17);
}

#[test]
fn flattened_transitive_alias_sees_growing_global_array() {
    let dir = tempdir().unwrap();
    let arena_path = dir.path().join("arena.spl");
    let facade_path = dir.path().join("facade.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        arena_path,
        "var values: [i32] = []\n\nfn push_value(value: i32):\n    values.push(value)\n",
    )
    .unwrap();
    fs::write(
        facade_path,
        "use arena.{values as imported_values, push_value}\n\nfn push_then_read(value: i32) -> i32:\n    push_value(value)\n    return imported_values[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use facade.{push_then_read}\n\nfn main() -> i32:\n    return push_then_read(31)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 31);
}

#[test]
fn flattened_same_named_global_arrays_remain_owner_isolated() {
    let dir = tempdir().unwrap();
    let left_path = dir.path().join("left.spl");
    let right_path = dir.path().join("right.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        left_path,
        "var values: [i32] = []\n\nfn push_left(value: i32):\n    values.push(value)\n\nfn read_left(index: i32) -> i32:\n    return values[index]\n",
    )
    .unwrap();
    fs::write(
        right_path,
        "var values: [i32] = []\n\nfn push_right(value: i32):\n    values.push(value)\n\nfn read_right(index: i32) -> i32:\n    return values[index]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use left.{push_left, read_left}\nuse right.{push_right, read_right}\n\nfn main() -> i32:\n    push_left(11)\n    push_right(22)\n    return read_left(0) * 100 + read_right(0)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 1122);
}

/// `insert` and `pop` take the same receiver re-seed path as `push`; each must
/// act on the owning module's list, not the last-written same-named one.
/// seed_same_named_module_lists_share_a_push_2026-12-24
#[test]
fn flattened_same_named_global_arrays_insert_pop_remain_owner_isolated() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    for side in ["left", "right"] {
        fs::write(
            dir.path().join(format!("{side}.spl")),
            format!(
                "var values: [i32] = []\n\nfn {side}_push(value: i32):\n    values.push(value)\n\nfn {side}_insert(value: i32):\n    values.insert(0, value)\n\nfn {side}_pop() -> i32:\n    return values.pop()\n\nfn {side}_len() -> i32:\n    return values.len()\n"
            ),
        )
        .unwrap();
    }
    fs::write(
        &main_path,
        "use left.{left_push, left_insert, left_pop, left_len}\nuse right.{right_push, right_insert, right_pop, right_len}\n\nfn main() -> i32:\n    left_push(1)\n    right_push(2)\n    left_insert(3)\n    right_insert(4)\n    val rp = right_pop()\n    val lp = left_pop()\n    return lp * 1000 + rp * 100 + left_len() * 10 + right_len()\n",
    )
    .unwrap();

    // left = [3, 1] -> pop 1; right = [4, 2] -> pop 2; each keeps one element.
    assert_eq!(evaluate_loaded(&main_path), 1211);
}

/// Runs `body` as the function `change()` on a module list that still holds
/// `[9, 8]` in the owner's store, twice, and compares the list with `want`.
fn assert_list_after(body: &str, want: &[i64]) {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    let body: String = body.lines().map(|line| format!("    {line}\n")).collect();
    let mut checks = format!("    if rows.len() != {}:\n        return 1\n", want.len());
    for (index, value) in want.iter().enumerate() {
        checks.push_str(&format!("    if rows[{index}] != {value}:\n        return {}\n", index + 2));
    }
    fs::write(
        &main_path,
        format!(
            "var rows: [i64] = []\n\nfn spoil():\n    rows = [8, 8]\n    rows[0] = 9\n\nfn change():\n{body}\nfn check() -> i32:\n{checks}    return 0\n\nfn main() -> i32:\n    spoil()\n    change()\n    val first = check()\n    if first != 0:\n        return first\n    spoil()\n    change()\n    return check()\n"
        ),
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0, "wrong list after:\n{body}");
}

/// A frame's `rows = [..]` reaches the owner's store only when the frame calls
/// out or returns. The next change in the same frame must start from the
/// assigned list, not from the store's older one.
/// seed_module_variable_assignment_undone_by_next_change_2026-12-26
#[test]
fn module_list_assignment_survives_the_next_change_in_the_frame() {
    assert_list_after("rows = []\nrows.push(7)", &[7]);
    assert_list_after("rows = [1, 2]\nrows.push(7)", &[1, 2, 7]);
    assert_list_after("rows = [1, 2]\nrows.pop()", &[1]);
    assert_list_after("rows = [4]\nval last = rows.pop()\nrows.push(last + 1)", &[5]);
    assert_list_after("rows = [1, 2]\nrows.insert(0, 5)", &[5, 1, 2]);
    assert_list_after("rows = [2, 1]\nrows.sort()", &[1, 2]);
    assert_list_after("rows = [2, 1]\nrows.clear()\nrows.push(3)", &[3]);
    assert_list_after("rows = [1]\nrows.extend([2, 3])", &[1, 2, 3]);
    assert_list_after("rows = [1]\nrows = rows + [2]", &[1, 2]);
    assert_list_after("rows = [1]\nrows += [2]", &[1, 2]);
    assert_list_after("rows = [1]\nrows[0] = 4\nrows.push(5)", &[4, 5]);
    assert_list_after("rows = []\nfor i in 0..3:\n    if i != 1:\n        rows.push(i)", &[0, 2]);
}

/// The other direction: what a callee or a lambda did to the list after the
/// assignment is newer than the frame's value and must not be lost.
#[test]
fn module_list_change_by_a_callee_survives_the_next_change_in_the_frame() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "var rows: [i64] = []\n\nfn add(x: i64) -> bool:\n    rows.push(x)\n    true\n\nfn by_call():\n    rows = [1]\n    add(5)\n    rows.push(3)\n\nfn by_map():\n    rows = [1]\n    val r = [5].map(\\x: rows.push(x))\n    rows.push(3)\n\nfn by_filter():\n    rows = [1]\n    val r = [5].filter(\\x: add(x))\n    rows += [3]\n\nfn by_early_lambda():\n    val f = \\x: rows.push(x)\n    rows = [1]\n    val r = [5].map(f)\n    rows.push(3)\n\nfn right() -> bool:\n    rows.len() == 3 and rows[0] == 1 and rows[1] == 5 and rows[2] == 3\n\nfn main() -> i32:\n    rows = [8, 8]\n    by_call()\n    if not right():\n        return 1\n    by_map()\n    if not right():\n        return 2\n    by_filter()\n    if not right():\n        return 3\n    rows = [8, 8]\n    by_early_lambda()\n    if not right():\n        return 4\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}

/// Numbers and text go through the same refresh in `x += y` and `x = x + y`.
#[test]
fn module_scalar_assignment_survives_the_next_change_in_the_frame() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "var n: i64 = 50\nvar s = \"old\"\n\nfn n_op():\n    n = 5\n    n += 1\n\nfn n_plain():\n    n = 6\n    n = n + 1\n\nfn s_op():\n    s = \"a\"\n    s += \"b\"\n\nfn s_plain():\n    s = \"c\"\n    s = s + \"d\"\n\nfn main() -> i32:\n    n_op()\n    if n != 6:\n        return 1\n    n_plain()\n    if n != 7:\n        return 2\n    s_op()\n    if s != \"ab\":\n        return 3\n    s_plain()\n    if s != \"cd\":\n        return 4\n    n = 9\n    n += 1\n    if n != 10:\n        return 5\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}

/// Every form of adding to a module variable more than once in one frame, in a
/// function and in `main`. Each step counts.
/// Measured on the seed of 2026-12-26: 94 of 125 forms kept only the last step.
#[test]
fn module_variable_additions_all_count_in_one_frame() {
    let types = [
        ("n", "var n = 0", "1", ["0", "1", "2", "3"]),
        ("n", "var n: i64 = 0", "1", ["0", "1", "2", "3"]),
        ("f", "var f = 0.0", "1.0", ["0.0", "1.0", "2.0", "3.0"]),
        ("s", "var s = \"\"", "\"a\"", ["\"\"", "\"a\"", "\"aa\"", "\"aaa\""]),
        ("r", "var r: [i64] = []", "[1]", ["[]", "[1]", "[1, 1]", "[1, 1, 1]"]),
    ];
    let shapes = [
        ("ADD\nADD", 2),
        ("for i in 0..3:\n    ADD", 3),
        ("var q = 0\nfor i in 0..3:\n    q = q + i\n    ADD", 3),
        ("for i in 0..3:\n    if i != 1:\n        ADD", 2),
        ("var j = 0\nwhile j < 3:\n    j = j + 1\n    ADD", 3),
        ("ADD\nother()\nADD", 2),
        ("ADD\nprint \".\"\nADD", 2),
    ];
    let indent = |body: &str| -> String { body.lines().map(|line| format!("    {line}\n")).collect() };
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    let mut wrong = Vec::new();
    for (name, decl, step, results) in &types {
        for add in [format!("{name} += {step}"), format!("{name} = {name} + {step}")] {
            for (shape, steps) in &shapes {
                let body = indent(&shape.replace("ADD", &add));
                let check = format!("    if {name} != {}:\n        return 1\n    return 0\n", results[*steps]);
                for in_main in [false, true] {
                    let (function, start) = if in_main { ("", body.as_str()) } else { (body.as_str(), "    change()\n") };
                    let function = if in_main { String::new() } else { format!("fn change():\n{function}\n") };
                    let source =
                        format!("{decl}\n\nfn other():\n    val a = 1\n\n{function}fn main() -> i32:\n{start}{check}");
                    fs::write(&main_path, &source).unwrap();
                    if evaluate_loaded(&main_path) != 0 {
                        wrong.push(source);
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} of 140 forms are wrong, first:\n{}", wrong.len(), wrong[0]);
}

/// A method's frame does not hold the module variable; the second addition was
/// refused with "cannot reassign to immutable variable".
#[test]
fn module_variable_additions_all_count_in_a_method() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "var n = 0\n\nclass Counter:\n    z: i64\n    me plain():\n        n = n + 1\n        n = n + 1\n    me op():\n        n += 1\n        n += 1\n    me mixed():\n        n += 1\n        n = n + 1\n\nfn main() -> i32:\n    var c = Counter(z: 0)\n    c.plain()\n    if n != 2:\n        return 1\n    c.op()\n    if n != 4:\n        return 2\n    c.mixed()\n    if n != 6:\n        return 3\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}

/// `xs.map(f)` with `f` a named function, a variable, a field or an element
/// reads and writes the globals as they are at the call.
#[test]
fn stored_callables_see_the_frames_global_writes() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "struct Holder:\n    f: fn(i64) -> i64\n\nvar n = 1\nvar rows: [i64] = []\n\nfn add_n(x: i64) -> i64: x + n\n\nfn keep(x: i64) -> i64:\n    rows.push(x)\n    x\n\nfn by_name() -> i64:\n    n = 5\n    [1].map(add_n)[0]\n\nfn by_variable() -> i64:\n    val g = add_n\n    n = 6\n    [1].map(g)[0]\n\nfn by_field(h: Holder) -> i64:\n    n = 7\n    [1].map(h.f)[0]\n\nfn by_element(fs: [fn(i64) -> i64]) -> i64:\n    n = 8\n    [1].map(fs[0])[0]\n\nfn by_push():\n    rows = [1]\n    val ys = [5].map(keep)\n    rows.push(3)\n\nfn main() -> i32:\n    if by_name() != 6:\n        return 1\n    if by_variable() != 7:\n        return 2\n    val h = Holder(f: \\x: x + n)\n    if by_field(h) != 8:\n        return 3\n    val fs = [\\x: x + n]\n    if by_element(fs) != 9:\n        return 4\n    rows = [9, 9]\n    by_push()\n    if rows.len() != 3 or rows[0] != 1 or rows[1] != 5 or rows[2] != 3:\n        return 5\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}

/// The function calls itself between its assignment and its push: the outer
/// push continues the list that the inner frame left.
#[test]
fn recursive_frames_hand_the_module_list_back() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "var rows: [i64] = [9, 9]\n\nfn deep(level: i64):\n    rows = [level]\n    if level > 0:\n        deep(level - 1)\n    rows.push(level)\n\nfn main() -> i32:\n    deep(2)\n    if rows.len() != 4 or rows[0] != 0 or rows[1] != 0 or rows[2] != 1 or rows[3] != 2:\n        return 1\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}

/// The same reset in an imported module, beside a second module whose list has
/// the same name, and with a list in a record and in a dict of the module.
#[test]
fn imported_module_list_assignment_survives_the_next_change_and_stays_isolated() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    for side in ["left", "right"] {
        fs::write(
            dir.path().join(format!("{side}.spl")),
            format!(
                "struct {side}_Box:\n    items: [i64]\n\nvar values: [i64] = [1]\nvar {side}_box = {side}_Box(items: [1])\nvar {side}_tab: Dict<text, [i64]> = {{}}\n\nfn {side}_store(value: i64):\n    values[0] = value\n\nfn {side}_reset(value: i64):\n    values = []\n    values.push(value)\n    {side}_box.items = []\n    {side}_box.items.push(value)\n    {side}_tab[\"a\"] = []\n    {side}_tab[\"a\"].push(value)\n\nfn {side}_sum() -> i64:\n    val listed = {side}_tab[\"a\"]\n    return values.len() * 100000 + values[0] * 10000 + {side}_box.items.len() * 1000 + {side}_box.items[0] * 100 + listed.len() * 10 + listed[0]\n"
            ),
        )
        .unwrap();
    }
    fs::write(
        &main_path,
        "use left.{left_store, left_reset, left_sum}\nuse right.{right_store, right_reset, right_sum}\n\nfn main() -> i32:\n    left_reset(6)\n    right_reset(7)\n    left_store(9)\n    right_store(8)\n    left_reset(2)\n    if left_sum() != 121212:\n        return 1\n    right_reset(3)\n    if right_sum() != 131313:\n        return 2\n    if left_sum() != 121212:\n        return 3\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}

#[test]
fn nested_local_shadow_reveals_latest_owner_global() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_value():\n    value = 7\n\nfn shadow_then_update() -> i32:\n    if true:\n        val value = 5\n        set_value()\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    return state.shadow_then_update() * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 77);
}

#[test]
fn imported_global_shadow_reveals_latest_defining_owner_value() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let worker_path = dir.path().join("worker.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_value():\n    value = 7\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        worker_path,
        "use state.{value, set_value}\n\nfn shadow_then_update() -> i32:\n    if true:\n        val value = 5\n        set_value()\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{read}\nuse worker.{shadow_then_update}\n\nfn main() -> i32:\n    return shadow_then_update() * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 77);
}

#[test]
fn nested_shadow_preserves_prior_write_and_same_value_nested_write() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_value(next: i32):\n    value = next\n\nfn assign_then_shadow() -> i32:\n    value = 7\n    if true:\n        val value = 5\n    return value\n\nfn assign_then_same_value_nested() -> i32:\n    value = 7\n    if true:\n        val value = 5\n        set_value(0)\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    val first = state.assign_then_shadow()\n    val second = state.assign_then_same_value_nested()\n    return first * 100 + second * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 700);
}

#[test]
fn tuple_shadow_reveals_latest_owner_global() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_value(next: i32):\n    value = next\n\nfn tuple_shadow_then_update() -> i32:\n    if true:\n        val (value, other) = (5, 6)\n        set_value(8)\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    return state.tuple_shadow_then_update() * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 88);
}

#[test]
fn imported_static_method_preserves_module_owner() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nclass Worker:\n    static fn set_value(next: i32) -> i32:\n        value = next\n        return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    return state.Worker.set_value(9) * 10 + state.read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_unflattened_clean(&main_path), 99);
}

#[test]
fn flattened_static_method_preserves_module_owner() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nclass Worker:\n    static fn set_value(next: i32) -> i32:\n        value = next\n        return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{Worker, read}\n\nfn main() -> i32:\n    return Worker.set_value(9) * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 99);
}

#[test]
fn flattened_instance_method_preserves_module_owner() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nclass Worker:\n    tag: i32\n\n    me set_value(next: i32) -> i32:\n        value = next\n        return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{Worker, read}\n\nfn main() -> i32:\n    var worker = Worker(tag: 0)\n    return worker.set_value(9) * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 99);
}

#[test]
fn flattened_context_hooks_preserve_module_owner() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nclass Guard:\n    tag: i32\n\n    fn __enter__() -> i32:\n        value = 7\n        return value\n\n    fn __exit__(exc, detail, trace):\n        if detail == nil and trace == nil:\n            value = 9\n        else:\n            value = 3\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{Guard, read}\n\nfn main() -> i32:\n    var entered = 0\n    with Guard(tag: 0) as value:\n        entered = value\n    return entered * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 79);
}

#[test]
fn flattened_lambda_publishes_captured_global_array_mutation() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var values: [i32] = [1]\n\nfn run() -> i32:\n    val append = \\:\n        values.push(7)\n    append()\n    return values.len()\n\nfn read_len() -> i32:\n    return values.len()\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{run, read_len}\n\nfn main() -> i32:\n    return run() * 10 + read_len()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 22);
}

#[test]
fn flattened_lambda_relays_nested_same_owner_write() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn inner():\n    value = 2\n\nfn run() -> i32:\n    value = 1\n    val update = \\:\n        inner()\n    update()\n    return value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{run, read}\n\nfn main() -> i32:\n    return run() * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 22);
}

#[test]
fn flattened_lambda_return_preserves_global_mutation() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var values: [i32] = []\n\nfn run() -> i32:\n    values.push(1)\n    val append = \\:\n        values.push(7)\n        return values.len()\n    append()\n    return values.len()\n\nfn read_len() -> i32:\n    return values.len()\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{run, read_len}\n\nfn main() -> i32:\n    return run() * 10 + read_len()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 22);
}

#[test]
fn flattened_lambda_local_shadow_does_not_publish_global() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 1\n\nfn run() -> i32:\n    val compute = \\:\n        val value = 7\n        return value\n    return compute() * 10 + value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{run, read}\n\nfn main() -> i32:\n    return run() * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 711);
}

#[test]
fn flattened_lambda_nested_shadow_does_not_publish_global() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 1\n\nfn run() -> i32:\n    val compute = \\:\n        if true:\n            val value = 7\n        return value\n    return compute() * 10 + value\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{run, read}\n\nfn main() -> i32:\n    return run() * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 111);
}

#[test]
fn selective_cache_retains_module_owner_metadata() {
    let dir = tempdir().unwrap();
    let lib_dir = dir.path().join("src/lib");
    fs::create_dir_all(&lib_dir).unwrap();
    let state_path = lib_dir.join("state.spl");
    let main_path = lib_dir.join("main.spl");
    let read_main_path = lib_dir.join("read_main.spl");
    fs::write(
        state_path,
        "var enabled = false\n\nfn enable():\n    enabled = true\n\nfn read() -> i32:\n    if enabled:\n        return 1\n    return 0\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import state\n\nfn main() -> i32:\n    state.enable()\n    return state.read()\n",
    )
    .unwrap();
    fs::write(
        &read_main_path,
        "import state\n\nfn main() -> i32:\n    return state.read()\n",
    )
    .unwrap();

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    assert_eq!(evaluate_unflattened(&main_path), 1);
    interpreter::clear_interpreter_state();
    interpreter::clear_module_cache_selective();
    assert_eq!(evaluate_unflattened(&read_main_path), 0);
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
}

#[test]
fn flattened_transitive_import_preserves_global_owner() {
    let dir = tempdir().unwrap();
    let leaf_path = dir.path().join("leaf.spl");
    let facade_path = dir.path().join("facade.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        leaf_path,
        "var value: i32 = 0\n\nfn set_value():\n    value = 7\n\nfn read_value() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        facade_path,
        "use leaf.{set_value, read_value}\n\nfn write_value():\n    set_value()\n\nfn read_through() -> i32:\n    return read_value()\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use facade.{write_value, read_through}\n\nfn main() -> i32:\n    write_value()\n    return read_through()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 7);
}

#[test]
fn flattened_export_use_alias_facade_reads_live_mutable_globals() {
    let dir = tempdir().unwrap();
    let leaf_path = dir.path().join("leaf.spl");
    let facade_path = dir.path().join("facade.spl");
    let consumer_path = dir.path().join("consumer.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        leaf_path,
        "var values: [i32] = []\n\nfn push_value(value: i32):\n    values.push(value)\n",
    )
    .unwrap();
    fs::write(facade_path, "export use leaf.{values as facade_values, push_value}\n").unwrap();
    fs::write(
        consumer_path,
        "use facade.{facade_values, push_value}\n\nfn push_then_read(value: i32) -> i32:\n    push_value(value)\n    return facade_values[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use consumer.{push_then_read}\n\nfn main() -> i32:\n    return push_then_read(41)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 41);
}

#[test]
fn flattened_export_use_glob_facade_keeps_two_live_global_owners() {
    // Glob marker expansion is intentionally eager: record_flattened_import_binding
    // copies globals/bindings that the source owner has registered already. This
    // proves the supported acyclic flattening order; cyclic re-export facades do
    // not yet have a deferred/fixpoint binding contract and must not be claimed
    // as supported by this regression.
    let dir = tempdir().unwrap();
    let leaf_path = dir.path().join("leaf.spl");
    let facade_path = dir.path().join("facade.spl");
    let consumer_path = dir.path().join("consumer.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        leaf_path,
        "var left: [i32] = []\nvar right: [i32] = []\n\nfn push_both(a: i32, b: i32):\n    left.push(a)\n    right.push(b)\n",
    )
    .unwrap();
    fs::write(facade_path, "export use leaf.*\n").unwrap();
    fs::write(
        consumer_path,
        "use facade.{left, right, push_both}\n\nfn push_then_read(a: i32, b: i32) -> i32:\n    push_both(a, b)\n    return left[0] * 100 + right[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use consumer.{push_then_read}\n\nfn main() -> i32:\n    return push_then_read(12, 3)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 1203);
}

#[test]
fn flattened_owner_keeps_private_state_across_colliding_helpers() {
    let dir = tempdir().unwrap();
    let core_path = dir.path().join("vmm_core.spl");
    let facade_path = dir.path().join("facade.spl");
    let collision_path = dir.path().join("paging.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        core_path,
        "var fallback_root: u64 = 0\n\nfn _load_root(value: u64):\n    fallback_root = value\n\nfn _read_root() -> u64:\n    return fallback_root\n\nfn init_root(value: u64):\n    _load_root(value)\n\nfn active_root() -> u64:\n    return _read_root()\n",
    )
    .unwrap();
    fs::write(facade_path, "use vmm_core.{init_root, active_root}\n").unwrap();
    fs::write(
        collision_path,
        "fn _load_root(value: u64):\n    val ignored = value\n\nfn _read_root() -> u64:\n    return 0\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "import vmm_core\nimport paging\nuse facade.{init_root, active_root}\n\nfn main() -> i32:\n    init_root(123)\n    return active_root().to_i32()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 123);
}

#[test]
fn real_vmm_sparse_init_preserves_active_root() {
    let dir = tempdir().unwrap();
    let test_dir = dir.path().join("test");
    fs::create_dir_all(&test_dir).unwrap();
    let main_path = test_dir.join("main.spl");
    fs::write(
        &main_path,
        "use os.kernel.boot.mmio.{mmio_reset_for_test}\nuse os.kernel.memory.pmm.{pmm_init_identity_range, pmm_get_manager}\nuse os.kernel.memory.vmm_core.{vmm_init_sparse_for_test, vmm_kernel_pml4_phys}\n\nfn main() -> i32:\n    mmio_reset_for_test()\n    if not pmm_init_identity_range(64 * 1024 * 1024, 1024 * 1024, 2 * 1024 * 1024):\n        return 1\n    if not vmm_init_sparse_for_test(pmm_get_manager(), 0):\n        return 2\n    if vmm_kernel_pml4_phys() == 0:\n        return 3\n    return 0\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 0);
}

// --- Lambda frame-lifecycle protocol (stage-4 stale-global class) ---
// Lambdas historically bypassed publish/refresh/sync, and selective capture
// (CowEnv::from_map) dropped imported-global owner metadata. Each test below
// fails without exec_lambda routing through the function-frame protocol.

#[test]
fn selective_lambda_capture_preserves_imported_global_owner_on_write() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var values: [i32] = []\n\nfn count() -> i32:\n    return values.len()\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{values, count}\n\nfn main() -> i32:\n    val f = \\x: values.push(x)\n    f(1)\n    f(2)\n    return count()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 2);
}

#[test]
fn lambda_sees_global_written_after_capture() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_two():\n    value = 2\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{set_two, read, value}\n\nfn main() -> i32:\n    val f = \\x: value + x\n    set_two()\n    return f(10)\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 12);
}

#[test]
fn deeper_global_write_inside_lambda_survives_lambda_return() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        state_path,
        "var value = 0\n\nfn set_two():\n    value = 2\n\nfn read() -> i32:\n    return value\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use state.{set_two, read}\n\nfn main() -> i32:\n    val f = \\x: set_two()\n    f(0)\n    return read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 2);
}

#[test]
fn lambda_parameter_shadowing_global_stays_local() {
    let dir = tempdir().unwrap();
    let state_path = dir.path().join("state.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(state_path, "var value = 0\n\nfn read() -> i32:\n    return value\n").unwrap();
    fs::write(
        &main_path,
        "use state.{read, value}\n\nfn main() -> i32:\n    val f = \\value: value + 1\n    val r = f(41)\n    return r * 10 + read()\n",
    )
    .unwrap();

    assert_eq!(evaluate_loaded(&main_path), 420);
}

#[test]
fn empty_lambdas_capture_math_variables_for_both_spellings() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    for spelling in [r"\:", r"\():", r"\ *:"] {
        let source = format!(
            "fn scope(x: i64, i: i64) -> i64:\n    val calc = {spelling} m{{sum(i, 1..2) (x + i)}}\n    return calc()\n\nfn main() -> i32:\n    return scope(4, 77)\n"
        );
        fs::write(&main_path, source).unwrap();
        assert_eq!(evaluate_loaded(&main_path), 11, "{spelling}");
    }
}

#[test]
fn empty_lambdas_capture_macro_arguments_for_both_spellings() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    for spelling in [r"\:", r"\():", r"\ *:"] {
        let source = format!(
            "fn scope(x: i64) -> i64:\n    val make = {spelling} vec!(x + 2)\n    return make()[0]\n\nfn main() -> i32:\n    return scope(5)\n"
        );
        fs::write(&main_path, source).unwrap();
        assert_eq!(evaluate_loaded(&main_path), 7, "{spelling}");
    }
}

#[test]
fn empty_lambdas_capture_i18n_bindings_for_both_spellings() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    for spelling in [r"\:", r"\():", r"\ *:"] {
        let source = format!(
            "fn scope(name: text) -> i32:\n    val greet = {spelling} Greet_\"Hi {{u}}\"{{u: name}}\n    if greet() == \"Hi Ada\":\n        return 1\n    return 0\n\nfn main() -> i32:\n    return scope(\"Ada\")\n"
        );
        fs::write(&main_path, source).unwrap();
        assert_eq!(evaluate_loaded(&main_path), 1, "{spelling}");
    }
}

#[test]
fn entry_top_level_reads_own_list_after_imported_same_named_list_changes() {
    let dir = tempdir().unwrap();
    let helper_path = dir.path().join("helper.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        &helper_path,
        "var rows: [i64] = []\npub fn change_rows():\n    rows = []\n    rows.push(4)\npub fn read_helper() -> i64:\n    rows[0]\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use helper.{change_rows, read_helper}\nvar rows: [i64] = [9, 8]\nchange_rows()\nreturn (rows[0] * 100 + rows[1] * 10 + read_helper()).to_i32()\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 984);
}

#[test]
fn entry_top_level_push_uses_own_list_after_imported_same_named_list_changes() {
    let dir = tempdir().unwrap();
    let helper_path = dir.path().join("helper.spl");
    let main_path = dir.path().join("main.spl");
    fs::write(
        &helper_path,
        "var rows: [i64] = []\npub fn change_rows():\n    rows = []\n    rows.push(4)\npub fn read_helper() -> i64:\n    rows.len()\n",
    )
    .unwrap();
    fs::write(
        &main_path,
        "use helper.{change_rows, read_helper}\nvar rows: [i64] = [9, 8]\nchange_rows()\nrows.push(7)\nreturn (rows.len() * 100 + rows[0] * 10 + read_helper()).to_i32()\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 391);
}

#[test]
fn builtin_method_with_field_or_element_arg_preserves_globals_and_callable_visibility() {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "struct Row:\n    key: text\n\nstruct Holder:\n    f: fn(i64) -> i64\n\nvar total: i64 = 0\nvar n: i64 = 1\n\nfn add_n(x: i64) -> i64: x + n\nfn is_pos(x: i64) -> bool: x > 0\nfn fallback() -> i64: n * 10\n\nfn check_field_arg() -> i64:\n    val xs = [\"a\", \"b\", \"c\"]\n    val row = Row(key: \"b\")\n    val keys = [\"b\"]\n    var i: i64 = 0\n    while i < 10:\n        total = i\n        if xs.contains(row.key) and xs.contains(keys[0]):\n            total = i + 1\n        i = i + 1\n    total\n\nfn check_chained_slice_map() -> i64:\n    n = 5\n    val ys = [1, 2].slice(0, 1).map(add_n)\n    ys[0]\n\nfn check_chained_filter_map_field(h: Holder) -> i64:\n    n = 7\n    val xs = [-1, 2]\n    val ys = xs.filter(is_pos).map(h.f)\n    ys[0]\n\nfn check_chained_first_or_else() -> i64:\n    val fb = \\: n * 10\n    n = 9\n    val empty: [i64] = []\n    val r = empty.first().or_else(fb)\n    r\n\nfn main() -> i32:\n    if check_field_arg() != 10:\n        return 1\n    if check_chained_slice_map() != 6:\n        return 2\n    val h = Holder(f: \\x: x + n)\n    if check_chained_filter_map_field(h) != 9:\n        return 3\n    if check_chained_first_or_else() != 90:\n        return 4\n    return 0\n",
    )
    .unwrap();
    assert_eq!(evaluate_loaded(&main_path), 0);
}
