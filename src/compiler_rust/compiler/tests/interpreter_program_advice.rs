//! Cross-module AOP advice registration and before-advice denial on the
//! Rust seed interpreter path.
//!
//! Bug: doc/08_tracking/bug/db/seed_advice_of_other_module_skipped_and_denial_ignored_2026-12-24.sdn
//! Fixture: test/fixtures/interp_program_advice/main.spl

use simple_compiler::interpreter;
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use simple_parser::Parser;
use std::collections::HashSet;
use std::fs;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

static INTERP_TEST_LOCK: Mutex<()> = Mutex::new(());

fn interp_lock() -> MutexGuard<'static, ()> {
    INTERP_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

const GUARD: &str = r#"var calls: i64 = 0

pub fn seen() -> i64:
    calls

pub fn note():
    calls = calls + 1

pub fn deny() -> Result<(), text>:
    Err("no entry")

on pc{ execution(* read_secret(..)) } use note before priority 10
on pc{ execution(* open_door(..)) } use deny before priority 10
"#;

const VAULT: &str = r#"pub fn read_secret() -> i64:
    7

pub fn open_door() -> Result<i64, text>:
    Ok(1)

pub fn plain() -> i64:
    3
"#;

const MAIN_FIXTURE: &str = r#"use interp_program_advice.guard.{seen}
use interp_program_advice.vault.{read_secret, open_door, plain}

fn main() -> i64:
    val a = read_secret()
    val s1 = seen()
    val door_denied = match open_door():
        case Ok(_): 0
        case Err(e):
            if e == "no entry": 1 else: 9
    val p = plain()
    val s2 = seen()
    a * 10000 + s1 * 1000 + door_denied * 100 + p * 10 + s2
"#;

fn run_with_files(flattened: bool, files: &[(&str, &str)], main_src: &str) -> Result<i32, String> {
    let dir = tempdir().expect("tempdir");
    let pkg = dir.path().join("interp_program_advice");
    fs::create_dir_all(&pkg).expect("create pkg dir");
    for (name, body) in files {
        fs::write(pkg.join(name), body).expect("write fixture file");
    }
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main_src).expect("write main.spl");

    let _serial = interp_lock();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::clear_bdd_state();
    let items = if flattened {
        load_module_with_imports(&main_path, &mut HashSet::new())
            .map_err(|e| e.to_string())?
            .items
    } else {
        Parser::new(main_src)
            .parse()
            .map_err(|e| e.to_string())?
            .items
    };
    interpreter::set_current_file(Some(main_path));
    let result = interpreter::evaluate_module(&items);
    interpreter::set_current_file(None);
    result.map_err(|e| e.to_string())
}

#[test]
fn cross_module_advice_runs_and_before_err_denies_in_both_loaders() {
    let files = [("guard.spl", GUARD), ("vault.spl", VAULT)];
    // a=7, s1=1, door_denied=1, p=3, s2=1 => 71131
    assert_eq!(
        run_with_files(true, &files, MAIN_FIXTURE),
        Ok(71131),
        "flattened loader"
    );
    assert_eq!(
        run_with_files(false, &files, MAIN_FIXTURE),
        Ok(71131),
        "runtime use loader"
    );
}

#[test]
fn denying_before_advice_stops_target_and_later_advice() {
    let guard = r#"var log: i64 = 0

pub fn get_log() -> i64:
    log

pub fn deny_high() -> Result<(), text>:
    log = log * 10 + 1
    Err("blocked")

pub fn after_low():
    log = log * 10 + 2

on pc{ execution(* open_door(..)) } use deny_high before priority 10
on pc{ execution(* open_door(..)) } use after_low before priority 1
"#;
    let main_src = r#"use interp_program_advice.guard.{get_log}
use interp_program_advice.vault.{open_door}

fn main() -> i64:
    val denied = match open_door():
        case Ok(_): 0
        case Err(e):
            if e == "blocked": 1 else: 9
    denied * 100 + get_log()
"#;
    let files = [("guard.spl", guard), ("vault.spl", VAULT)];
    assert_eq!(run_with_files(true, &files, main_src), Ok(101), "flattened loader");
    assert_eq!(run_with_files(false, &files, main_src), Ok(101), "runtime use loader");
}

#[test]
fn denying_before_advice_errors_when_target_does_not_return_result() {
    let guard = r#"pub fn deny() -> Result<(), text>:
    Err("forbidden")

on pc{ execution(* read_secret(..)) } use deny before priority 10
"#;
    let main_src = r#"use interp_program_advice.guard.{deny}
use interp_program_advice.vault.{read_secret}

fn main() -> i64:
    read_secret()
"#;
    let files = [("guard.spl", guard), ("vault.spl", VAULT)];
    for flattened in [true, false] {
        let err = run_with_files(flattened, &files, main_src)
            .expect_err("non-Result target denied by before advice must fail");
        assert!(
            err.contains("deny") && err.contains("read_secret") && err.contains("forbidden"),
            "unexpected error (flattened={flattened}): {err}"
        );
    }
}

#[test]
fn stateless_advice_module_runs_exactly_once() {
    let counter = r#"var hits: i64 = 0

pub fn bump():
    hits = hits + 1

pub fn get_hits() -> i64:
    hits
"#;
    // Stateless module: no var/let/const of its own, only imports `bump` and declares advice.
    let stateless_guard = r#"use interp_program_advice.counter.{bump}

pub fn note():
    bump()

on pc{ execution(* read_secret(..)) } use note before priority 10
"#;
    let main_src = r#"use interp_program_advice.counter.{get_hits}
use interp_program_advice.stateless_guard.{note}
use interp_program_advice.vault.{read_secret}

fn main() -> i64:
    val v = read_secret()
    v * 10 + get_hits()
"#;
    let files = [
        ("counter.spl", counter),
        ("stateless_guard.spl", stateless_guard),
        ("vault.spl", VAULT),
    ];
    assert_eq!(run_with_files(true, &files, main_src), Ok(71), "flattened loader");
    assert_eq!(run_with_files(false, &files, main_src), Ok(71), "runtime use loader");
}

#[test]
fn two_distinct_modules_with_identical_pointcut_name_and_priority_both_run() {
    let counter = r#"var total: i64 = 0

pub fn add(n: i64):
    total = total + n

pub fn get_total() -> i64:
    total
"#;
    let guard_a = r#"use interp_program_advice.counter.{add}

pub fn note():
    add(1)

on pc{ execution(* read_secret(..)) } use note before priority 10
"#;
    let guard_b = r#"use interp_program_advice.counter.{add}

pub fn note():
    add(10)

on pc{ execution(* read_secret(..)) } use note before priority 10
"#;
    let main_src = r#"use interp_program_advice.counter.{get_total}
use interp_program_advice.guard_a
use interp_program_advice.guard_b
use interp_program_advice.vault.{read_secret}

fn main() -> i64:
    val _ = read_secret()
    get_total()
"#;
    let files = [
        ("counter.spl", counter),
        ("guard_a.spl", guard_a),
        ("guard_b.spl", guard_b),
        ("vault.spl", VAULT),
    ];
    assert_eq!(run_with_files(true, &files, main_src), Ok(11), "flattened loader");
    assert_eq!(run_with_files(false, &files, main_src), Ok(11), "runtime use loader");
}

#[test]
fn same_named_function_in_entry_does_not_hijack_other_module_advice() {
    let counter = r#"var tag: i64 = 0

pub fn set_tag(n: i64):
    tag = tag + n

pub fn get_tag() -> i64:
    tag
"#;
    let guard = r#"use interp_program_advice.counter.{set_tag}

fn note():
    set_tag(7)

pub fn touch() -> i64:
    0

on pc{ execution(* read_secret(..)) } use note before priority 10
"#;
    // Entry defines its own same-named `note()` that must NOT hijack guard's `note()`.
    let main_src = r#"use interp_program_advice.counter.{set_tag, get_tag}
use interp_program_advice.guard.{touch}
use interp_program_advice.vault.{read_secret}

fn note():
    set_tag(99)

fn main() -> i64:
    val _ = touch()
    val _ = read_secret()
    get_tag()
"#;
    let files = [
        ("counter.spl", counter),
        ("guard.spl", guard),
        ("vault.spl", VAULT),
    ];
    assert_eq!(run_with_files(true, &files, main_src), Ok(7), "flattened loader");
    assert_eq!(run_with_files(false, &files, main_src), Ok(7), "runtime use loader");
}

#[test]
fn qualified_module_call_honors_before_err_denial() {
    let main_src = r#"use interp_program_advice.guard.{seen}
use interp_program_advice.vault

fn main() -> i64:
    val a = vault.read_secret()
    val s1 = seen()
    val denied = match vault.open_door():
        case Ok(_): 0
        case Err(e):
            if e == "no entry": 1 else: 9
    val p = vault.plain()
    val s2 = seen()
    a * 10000 + s1 * 1000 + denied * 100 + p * 10 + s2
"#;
    let files = [("guard.spl", GUARD), ("vault.spl", VAULT)];
    assert_eq!(run_with_files(true, &files, main_src), Ok(71131), "flattened loader");
    assert_eq!(run_with_files(false, &files, main_src), Ok(71131), "runtime use loader");
}
