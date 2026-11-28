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
