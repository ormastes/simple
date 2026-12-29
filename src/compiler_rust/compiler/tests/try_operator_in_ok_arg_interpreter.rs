//! `?` nested inside an `Ok(...)` argument must propagate the `Err` out of the
//! enclosing function (seed_interp_try_inside_ok_arg_no_early_return_2026-11-06).
//!
//! The record's repro `Ok(self.row(node)?.op)` reads `?.` as ONE token (both the
//! seed and the pure-Simple lexer). Its meaning follows the receiver (owner
//! decision 2026-12-29): on a `Result` it is `(self.row(node)?).op`, on an
//! optional it is safe navigation. These tests pin both, so a future change to
//! either is a visible decision.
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

const POOL: &str = "class Row:
    op: i64
class Pool:
    rows: Dict<i64, Row>
    fn row(node: i64) -> Result<Row, text>:
        if not self.rows.contains_key(node):
            return Err(\"no row\")
        Ok(self.rows[node])
    fn op_paren(node: i64) -> Result<i64, text>:
        Ok((self.row(node)?).op)
    fn op_whole(node: i64) -> Result<Row, text>:
        Ok(self.row(node)?)
    fn op_member(node: i64) -> Result<i64, text>:
        Ok(self.row(node)?.op)
fn plain(x: i64) -> Result<i64, text>:
    if x < 0:
        return Err(\"neg\")
    Ok(x)
fn wrap(x: i64) -> Result<i64, text>:
    Ok(plain(x)? + 1)
";

fn check(body: &str) -> Result<i32, String> {
    run_program(&format!("{POOL}fn main() -> i64:\n{body}"))
}

#[test]
fn try_in_ok_arg_propagates_err_from_free_function() {
    assert_eq!(check("    if wrap(-1).is_err():\n        return 1\n    0\n"), Ok(1));
    assert_eq!(check("    if wrap(4).unwrap() == 5:\n        return 1\n    0\n"), Ok(1));
}

#[test]
fn try_in_ok_arg_propagates_err_from_method() {
    let src = "    val p = Pool(rows: {})\n    if p.op_whole(9).is_err() and p.op_paren(9).is_err():\n        return 1\n    0\n";
    assert_eq!(check(src), Ok(1));
}

#[test]
fn parenthesized_try_then_field_reads_the_ok_payload() {
    let src = "    val p = Pool(rows: {3: Row(op: 42)})\n    p.op_paren(3).unwrap()\n";
    assert_eq!(check(src), Ok(42));
}

#[test]
fn question_dot_on_a_result_is_try_then_member() {
    let err = "    val p = Pool(rows: {})\n    if p.op_member(9).is_err():\n        return 1\n    0\n";
    assert_eq!(check(err), Ok(1));
    let ok = "    val p = Pool(rows: {3: Row(op: 42)})\n    p.op_member(3).unwrap()\n";
    assert_eq!(check(ok), Ok(42));
}

#[test]
fn question_dot_on_an_optional_is_safe_navigation() {
    let src = "    val none: Row? = nil\n    val some: Row? = Some(Row(op: 40))\n    (none?.op ?? 2) + (some?.op ?? 0)\n";
    assert_eq!(check(src), Ok(42));
}
