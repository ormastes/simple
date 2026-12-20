//! A selective (group) `use` must bind exactly its named items in the
//! interpreter's owner-binding table; a later selective import must not
//! rebind them through its own module's surface.
//!
//! The runtime `use`-statement processor pushed a whole-surface binding
//! LAYER for every import, including `use m.{x}` group imports, and a pushed
//! layer evicts the explicit forward bindings it overlaps. Importing
//! `{make_token}` from `mod_a` and then anything at all from `mod_b` (which
//! also exports a same-named `make_token`) rebound `make_token` to `mod_b`:
//! the constructed value then carried `mod_b`'s `Token` identity and every
//! `mod_a`-typed parameter provably rejected it --
//! "ambiguous call to `token_value`: argument of class `Token` selects none
//! of the overloads", order-dependent on which module registered first.
//!
//! Bug: doc/08_tracking/bug/seed_overload_owner_flattened_param_order_dependent_rejection_2026-12-06.md
use simple_compiler::interpreter;
use simple_parser::Parser;
use std::fs;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

/// Serialize interpreter evaluations in this binary: interpreter fault
/// counters are process-global while the rest of its state is thread-local
/// (same rationale as `interpreter_flattened_module_globals.rs`).
static INTERP_TEST_LOCK: Mutex<()> = Mutex::new(());

fn interp_lock() -> MutexGuard<'static, ()> {
    INTERP_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

const MOD_A: &str = "pub class Token:\n    v: i64\n\npub fn make_token(v: i64) -> Token:\n    Token(v: v)\n\npub fn token_value(t: Token) -> i64:\n    t.v\n";

// Same-named class (same layout) and same-named constructor as `mod_a`, the
// shape of `placement_contracts/handles.spl` vs `identity/entity_id.spl`.
const MOD_B: &str = "pub class Token:\n    v: i64\n\npub fn make_token(v: i64) -> Token:\n    Token(v: 1000 + v)\n\npub fn other() -> i64:\n    5\n";

/// Evaluate `main_src` with the runtime `use`-statement path (the
/// script-eval lane `bin/simple run` uses: no flattening, every `use` goes
/// through `process_use_stmt`), with each module file next to it.
fn run_unflattened(main_src: &str) -> Result<i32, String> {
    let _serial = interp_lock();
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("mod_a.spl"), MOD_A).unwrap();
    fs::write(dir.path().join("mod_b.spl"), MOD_B).unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, main_src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(main_src).parse().unwrap();
    interpreter::set_current_file(Some(main_path.clone()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e:?}"))
}

fn assert_binds_first_import(main_src: &str, expected: i32) {
    let result = run_unflattened(main_src);
    assert!(
        !matches!(&result, Err(e) if e.contains("selects none of the overloads")),
        "a selective import's binding must not be rebound by a later selective import: {result:?}"
    );
    assert_eq!(result, Ok(expected));
}

#[test]
fn later_group_import_does_not_rebind_earlier_imported_name() {
    // Reproducer: `use mod_b.{other}` names only `other`; it must not rebind
    // `make_token` (mod_b's surface also carries a `make_token`).
    let main = "use mod_a.{Token, make_token, token_value}\nuse mod_b.{other}\n\nfn main() -> i64:\n    val t = make_token(7)\n    token_value(t) + other()\n";
    assert_binds_first_import(main, 12);
}

#[test]
fn group_import_binding_is_statement_order_independent() {
    // Prevention: the same imports in the opposite order must select the
    // same definitions -- binding resolution may not depend on which module
    // registered last.
    let main = "use mod_b.{other}\nuse mod_a.{Token, make_token, token_value}\n\nfn main() -> i64:\n    val t = make_token(7)\n    token_value(t) + other()\n";
    assert_binds_first_import(main, 12);
}

#[test]
fn aliased_group_item_still_binds() {
    // The alias path recorded explicit bindings before the fix too; pin it.
    let main = "use mod_a.{Token, make_token as mk, token_value}\nuse mod_b.{other}\n\nfn main() -> i64:\n    token_value(mk(7)) + other()\n";
    assert_binds_first_import(main, 12);
}

#[test]
fn unaliased_group_items_all_bind() {
    // Every named item of a group import binds, not only aliased ones.
    let main = "use mod_a.{Token, token_value, make_token}\nuse mod_b.{other}\n\nfn main() -> i64:\n    val a = token_value(make_token(1))\n    val b = token_value(make_token(2))\n    a * 100 + b * 10 + other()\n";
    assert_binds_first_import(main, 125);
}
