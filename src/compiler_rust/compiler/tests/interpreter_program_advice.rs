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
