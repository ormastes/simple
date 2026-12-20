//! `pending "desc":` / `ignore_it "desc":` bound to the legacy vendored
//! `std.spec.dsl` must register their example in the same (Rust BDD harness)
//! registry the builtin `describe` populates.
//!
//! The builtin `describe`/`context` arms keep the current group in the Rust
//! harness; the vendored `.spl` `pending`/`ignore_it` bodies read that
//! module's own `current_group` variable, which nothing set, so a spec
//! unit-testing `std.spec.dsl` panicked with "pending() must be called
//! within a describe or context block" inside a registered group
//! (test/01_unit/spec/dsl_spec.spl: declared 29 vs executed 14, and the
//! ignore_it panic aborted the run).
//!
//! The spec file must live under the repository (the vendored
//! `src/compiler_rust/lib/std/src/spec/dsl.spl` is found by walking up to
//! the repo root), so these tests write it under `src/compiler_rust/target/`.
use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use std::sync::{Mutex, MutexGuard};

static INTERP_TEST_LOCK: Mutex<()> = Mutex::new(());

fn interp_lock() -> MutexGuard<'static, ()> {
    INTERP_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

/// Evaluate `spec_src` exactly like `run_file_interpreted` (the
/// `bin/simple test` interpreter lane): flatten with lazy deferral, then
/// `evaluate_module_owned`. Returns the program's exit code.
///
/// The spec must live under a `test/` path component: the vendored
/// `std.spec.dsl` fns are private, and the loader's private-import gate
/// exempts test callers (`is_test_caller`) — the same exemption the real
/// `test/01_unit/spec/dsl_spec.spl` relies on.
fn run_spec(name: &str, spec_src: &str) -> Result<i32, String> {
    let _serial = interp_lock();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../target/test/legacy_dsl_pending_ignore_it")
        .canonicalize()
        .unwrap_or_else(|_| {
            let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../target/test/legacy_dsl_pending_ignore_it");
            fs::create_dir_all(&dir).unwrap();
            dir.canonicalize().unwrap()
        });
    let spec = dir.join(format!("{name}_spec.spl"));
    fs::write(&spec, spec_src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::clear_bdd_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports_deferring_lazy(&spec, &mut HashSet::new())
            .map_err(|e| format!("load: {e}"))?;
    interpreter::set_current_file(Some(spec.clone()));
    let result = interpreter::evaluate_module_owned(module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e}"))
}

const PREAMBLE: &str = "use std.spec.dsl.{describe, it, pending, ignore_it}\nuse std.spec.registry.{get_all_groups, reset_registry}\n\n";

#[test]
fn pending_with_block_registers_a_skipped_example() {
    // Reproducer: panicked with "pending() must be called within a describe
    // or context block" before the fix.
    let main = format!(
        "{PREAMBLE}fn main() -> i64:\n    reset_registry()\n    describe \"T\":\n        pending \"not yet\":\n            nil\n    val groups = get_all_groups()\n    if groups.len() != 1: return 1\n    val examples = groups[0].test_examples\n    if examples.len() != 1: return 2\n    if not examples[0].is_pending(): return 3\n    if not examples[0].is_skipped: return 4\n    0\n"
    );
    let result = run_spec("pending_registers", &main);
    assert!(
        !matches!(&result, Err(e) if e.contains("must be called within a describe")),
        "legacy-bound pending must not read split module state: {result:?}"
    );
    assert_eq!(result, Ok(0));
}

#[test]
fn ignore_it_with_block_registers_an_ignored_example() {
    // Reproducer for the ignore_it half (its panic aborted the whole spec).
    let main = format!(
        "{PREAMBLE}fn main() -> i64:\n    reset_registry()\n    describe \"T\":\n        ignore_it \"never\":\n            nil\n    val groups = get_all_groups()\n    if groups.len() != 1: return 1\n    val examples = groups[0].test_examples\n    if examples.len() != 1: return 2\n    if not examples[0].is_ignored(): return 3\n    0\n"
    );
    let result = run_spec("ignore_it_registers", &main);
    assert!(
        !matches!(&result, Err(e) if e.contains("must be called within a describe")),
        "legacy-bound ignore_it must not read split module state: {result:?}"
    );
    assert_eq!(result, Ok(0));
}

#[test]
fn nested_group_examples_stay_in_their_own_group() {
    // Prevention: examples registered by the new arms land in the CURRENT
    // group, so a nested context's pending example must not leak into the
    // parent group and vice versa.
    let main = format!(
        "{PREAMBLE}use std.spec.dsl.{{context}}\n\nfn main() -> i64:\n    reset_registry()\n    describe \"T\":\n        pending \"outer\":\n            nil\n        context \"inner\":\n            ignore_it \"nested\":\n                nil\n    val groups = get_all_groups()\n    if groups.len() != 1: return 1\n    if groups[0].test_examples.len() != 1: return 2\n    if groups[0].children.len() != 1: return 3\n    if groups[0].children[0].test_examples.len() != 1: return 4\n    if not groups[0].children[0].test_examples[0].is_ignored(): return 5\n    0\n"
    );
    assert_eq!(run_spec("nested_groups", &main), Ok(0));
}
