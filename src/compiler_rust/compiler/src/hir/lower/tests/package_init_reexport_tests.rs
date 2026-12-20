//! A selective import of a package whose `__init__.spl` re-exports a sibling's
//! function with a bare `export f` must resolve to THAT sibling's body when a
//! co-compiled module defines the same name. The import binding names the
//! `__init__.spl`, which declares nothing and records no edge, so the call
//! used to be reported "neither defines nor imports" and the whole unit fell
//! back to the interpreter.
//! Bug: doc/08_tracking/bug/cuda_available_reexport_ambiguity_drops_jit_2026-11-30.md

use std::fs;
use std::path::Path;

fn function_text(hir: &crate::hir::HirModule, name: &str) -> String {
    let function = hir.functions.iter().find(|f| f.name == name).expect("function");
    format!("{function:?}")
}

fn owner_symbol(path: &Path, name: &str) -> String {
    let owner = crate::interpreter::normalize_path_key(path).to_string_lossy().into_owned();
    crate::interpreter::flatten_owner_mangled_name(&owner, name)
}

fn write_package(root: &Path, pkg: &str, body_file: &str, value: i64) {
    let dir = root.join(pkg);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("__init__.spl"), "export dup_fn\n").unwrap();
    fs::write(dir.join(body_file), format!("pub fn dup_fn() -> i64:\n    {value}\n")).unwrap();
}

fn load_and_lower(root: &Path) -> Result<crate::hir::HirModule, String> {
    // `ua` imports with the multi-line braced form, `ub` with the one-line form.
    fs::write(root.join("ua.spl"), "use pa.{\n    dup_fn\n}\n\npub fn user_a() -> i64:\n    dup_fn()\n").unwrap();
    fs::write(root.join("ub.spl"), "use pb.{dup_fn}\n\npub fn user_b() -> i64:\n    dup_fn()\n").unwrap();
    let entry = root.join("main.spl");
    fs::write(&entry, "use ua.{user_a}\nuse ub.{user_b}\n\nfn main() -> i64:\n    user_a() + user_b()\n").unwrap();
    crate::pipeline::module_loader::clear_module_source_text_cache();
    let ast = crate::pipeline::module_loader::load_module_with_imports(&entry, &mut std::collections::HashSet::new())
        .expect("load flattened imports");
    crate::hir::lower(&ast).map_err(|e| format!("{e}"))
}

#[test]
fn bare_init_export_resolves_to_the_defining_sibling() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write_package(root, "pa", "mod.spl", 1);
    write_package(root, "pb", "mod.spl", 2);

    let hir = load_and_lower(root).unwrap_or_else(|e| panic!("must lower without ambiguity: {e}"));
    let pa_symbol = owner_symbol(&root.join("pa").join("mod.spl"), "dup_fn");
    let pb_symbol = owner_symbol(&root.join("pb").join("mod.spl"), "dup_fn");
    let user_a = function_text(&hir, "user_a");
    let user_b = function_text(&hir, "user_b");
    assert!(!user_a.contains(&pb_symbol), "user_a must not call pb's body: {user_a}");
    assert!(!user_b.contains(&pa_symbol), "user_b must not call pa's body: {user_b}");
    // Each caller names its OWN owner's definition: the owner-mangled symbol,
    // or the bare name that exactly one colliding definition keeps
    // (`flatten_emitted_symbol`). Both on the bare name would be one body.
    let bare = "Global(\"dup_fn\")";
    let a_mangled = user_a.contains(&pa_symbol);
    let b_mangled = user_b.contains(&pb_symbol);
    assert!(a_mangled || user_a.contains(bare), "user_a must call pa's body: {user_a}");
    assert!(b_mangled || user_b.contains(bare), "user_b must call pb's body: {user_b}");
    assert!(a_mangled || b_mangled, "both callers bound one bare body: {user_a} / {user_b}");
}

#[test]
fn two_package_siblings_defining_the_name_stay_ambiguous() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write_package(root, "pa", "mod.spl", 1);
    fs::write(root.join("pa").join("extra.spl"), "pub fn dup_fn() -> i64:\n    3\n").unwrap();
    write_package(root, "pb", "mod.spl", 2);
    fs::write(root.join("ua.spl"), "use pa.{\n    dup_fn\n}\n\npub fn user_a() -> i64:\n    dup_fn()\n").unwrap();
    fs::write(root.join("ub.spl"), "use pb.{dup_fn}\n\npub fn user_b() -> i64:\n    dup_fn()\n").unwrap();

    // `ub` is lowered first. Its single-sibling package must resolve through
    // the bare-export binding, so the refusal is reported for `ua`, whose
    // package has two sibling bodies the bare export cannot choose between.
    let err = lower_entry(root, "use ub.{user_b}\nuse ua.{user_a}\n\nfn main() -> i64:\n    user_b() + user_a()\n")
        .expect_err("two sibling bodies must not be guessed between");
    assert!(err.contains("ambiguous call to `dup_fn`: 3 co-compiled definitions"), "{err}");
    assert!(err.contains("ua.spl` neither defines nor imports it"), "the refusal must be ua's, not ub's: {err}");
}

/// Writes `main.spl` under `root`, loads it through the module loader and lowers it.
fn lower_entry(root: &Path, entry_src: &str) -> Result<crate::hir::HirModule, String> {
    let entry = root.join("main.spl");
    fs::write(&entry, entry_src).unwrap();
    crate::pipeline::module_loader::clear_module_source_text_cache();
    let ast = crate::pipeline::module_loader::load_module_with_imports(&entry, &mut std::collections::HashSet::new())
        .expect("load flattened imports");
    crate::hir::lower(&ast).map_err(|e| format!("{e}"))
}

/// A glob facade `__init__.spl` (`export use sub.*`) beside a sibling that also
/// defines the name resolves to the glob target, exactly as before the bare
/// export fix: only a BARE `export f` names the sibling that defines `f`.
#[test]
fn glob_init_facade_resolves_to_its_glob_target_not_another_sibling() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let pkg = root.join("pg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export use sub.*\n").unwrap();
    fs::write(pkg.join("sub.spl"), "pub fn dup_fn() -> i64:\n    1\n").unwrap();
    fs::write(pkg.join("other.spl"), "pub fn dup_fn() -> i64:\n    3\n").unwrap();
    fs::write(root.join("ua.spl"), "use pg.{dup_fn}\n\npub fn user_a() -> i64:\n    dup_fn()\n").unwrap();

    let hir = lower_entry(root, "use ua.{user_a}\n\nfn main() -> i64:\n    user_a()\n")
        .unwrap_or_else(|e| panic!("the glob target must be selected: {e}"));
    let user_a = function_text(&hir, "user_a");
    let other = owner_symbol(&pkg.join("other.spl"), "dup_fn");
    assert!(!user_a.contains(&other), "user_a must not call the non-exported sibling: {user_a}");
}

/// `use pkg.*` reaches only what `pkg/__init__.spl` exports. A public helper of
/// the sibling that the `__init__` does NOT export must not be bound through
/// the glob when another co-compiled module defines the same name.
#[test]
fn glob_import_of_package_does_not_bind_a_non_exported_sibling_helper() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let pkg = root.join("ph");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export dup_fn\n").unwrap();
    fs::write(pkg.join("mod.spl"), "pub fn dup_fn() -> i64:\n    1\n\npub fn helper_fn() -> i64:\n    7\n").unwrap();
    fs::write(root.join("hb.spl"), "pub fn helper_fn() -> i64:\n    8\n").unwrap();
    fs::write(root.join("ua.spl"), "use ph.*\n\npub fn user_a() -> i64:\n    helper_fn()\n").unwrap();
    fs::write(root.join("ub.spl"), "use hb.{helper_fn}\n\npub fn user_b() -> i64:\n    helper_fn()\n").unwrap();

    let err = lower_entry(root, "use ua.{user_a}\nuse ub.{user_b}\n\nfn main() -> i64:\n    user_a() + user_b()\n")
        .expect_err("`use ph.*` must not bind a helper ph does not export");
    assert!(err.contains("ambiguous call to `helper_fn`"), "{err}");
    assert!(err.contains("ua.spl` neither defines nor imports it"), "{err}");
}

/// An aliased `export dup_fn as pq_fn` records no edge: the importer requests
/// `pq_fn`, so the loader never splices the sibling defining `dup_fn`, and an
/// edge would bind `pq_fn` to the only `dup_fn` in the unit -- another
/// module's (measured: `Global("dup_fn")` of other.spl). Unresolved is correct.
#[test]
fn aliased_bare_init_export_is_skipped_not_bound_to_another_module() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let pkg = root.join("pq");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export dup_fn as pq_fn\n").unwrap();
    fs::write(pkg.join("mod.spl"), "pub fn dup_fn() -> i64:\n    1\n").unwrap();
    fs::write(root.join("other.spl"), "pub fn dup_fn() -> i64:\n    2\n").unwrap();
    fs::write(root.join("ua.spl"), "use pq.{pq_fn}\n\npub fn user_a() -> i64:\n    pq_fn()\n").unwrap();
    fs::write(root.join("ub.spl"), "use other.{dup_fn}\n\npub fn user_b() -> i64:\n    dup_fn()\n").unwrap();

    let err = lower_entry(root, "use ub.{user_b}\nuse ua.{user_a}\n\nfn main() -> i64:\n    user_b() + user_a()\n")
        .expect_err("pq_fn must not resolve to other.spl's dup_fn");
    assert!(err.contains("Unknown variable: pq_fn while lowering user_a"), "{err}");
}

/// A package sibling spliced in under its `__init__.spl` keeps its OWN
/// imports. Its `use` statements used to be turned into binding markers by the
/// `__init__`'s strip pass, i.e. recorded as imports of the `__init__`: the
/// sibling's functions had no bindings at all and every colliding name they
/// called was "neither defined nor imported" (`fs/path.spl`'s `file_exists`).
/// Bug: doc/08_tracking/bug/seed_jit_package_sibling_imports_attributed_to_init_2026-12-01.md
#[test]
fn package_sibling_imports_are_recorded_under_the_sibling() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("lib_a.spl"), "pub fn dup_fn() -> i64:\n    11\n").unwrap();
    fs::write(root.join("lib_b.spl"), "pub fn dup_fn() -> i64:\n    22\n").unwrap();
    let pkg = root.join("pk");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export pk_user\n").unwrap();
    fs::write(
        pkg.join("user_mod.spl"),
        "use lib_a.{dup_fn}\n\npub fn pk_user() -> i64:\n    dup_fn()\n",
    )
    .unwrap();

    let hir = lower_entry(
        root,
        "use pk.{pk_user}\nuse lib_b.{dup_fn as b_dup}\n\nfn main() -> i64:\n    pk_user() + b_dup()\n",
    )
    .unwrap_or_else(|e| panic!("the sibling's own import must select lib_a's dup_fn: {e}"));
    let pk_user = function_text(&hir, "pk_user");
    let lib_b = owner_symbol(&root.join("lib_b.spl"), "dup_fn");
    assert!(!pk_user.contains(&lib_b), "pk_user must not call lib_b's body: {pk_user}");
}

/// A `pub use m.*` sibling is a candidate definer of a bare `export f` only
/// when `m` might define `f`. It used to match every name, so `std.io`'s
/// `export file_exists` (sole definer `file_ops.spl`) recorded no edge once
/// any sibling re-exported an ABI module wholesale.
#[test]
fn glob_reexporting_sibling_does_not_shadow_the_real_definer() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("lib_c.spl"), "pub fn dup_fn() -> i64:\n    44\n").unwrap();
    let pkg = root.join("pq");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export dup_fn\n").unwrap();
    fs::write(pkg.join("defs.spl"), "pub fn dup_fn() -> i64:\n    33\n").unwrap();
    fs::write(pkg.join("abi_src.spl"), "pub fn abi_only() -> i64:\n    1\n").unwrap();
    fs::write(pkg.join("abi.spl"), "pub use pq.abi_src.*\n").unwrap();

    let hir = lower_entry(
        root,
        "use pq.{dup_fn}\nuse lib_c.{dup_fn as c_dup}\n\nfn main() -> i64:\n    dup_fn() + c_dup()\n",
    )
    .unwrap_or_else(|e| panic!("`export dup_fn` must resolve to pq/defs.spl: {e}"));
    let main = function_text(&hir, "main");
    let defs = owner_symbol(&pkg.join("defs.spl"), "dup_fn");
    let lib_c = owner_symbol(&root.join("lib_c.spl"), "dup_fn");
    let bare = "Global(\"dup_fn\")";
    assert!(main.contains(&defs) || main.contains(bare), "main must call pq/defs.spl's dup_fn: {main}");
    assert!(main.contains(&lib_c) || main.contains(bare), "c_dup must call lib_c's dup_fn: {main}");
    assert!(main.contains(&defs) || main.contains(&lib_c), "both calls bound one bare body: {main}");
}

/// The same `pub use m.*` sibling stays a candidate when `m` might define the
/// name: two possible definers are still ambiguous (fail-closed).
#[test]
fn glob_reexporting_sibling_that_may_define_the_name_stays_ambiguous() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("lib_c.spl"), "pub fn dup_fn() -> i64:\n    44\n").unwrap();
    let pkg = root.join("pr");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export dup_fn\n").unwrap();
    fs::write(pkg.join("defs.spl"), "pub fn dup_fn() -> i64:\n    33\n").unwrap();
    fs::write(pkg.join("abi_src.spl"), "pub fn dup_fn() -> i64:\n    55\n").unwrap();
    fs::write(pkg.join("abi.spl"), "pub use pr.abi_src.*\n").unwrap();

    let err = lower_entry(
        root,
        "use pr.{dup_fn}\nuse lib_c.{dup_fn as c_dup}\n\nfn main() -> i64:\n    dup_fn() + c_dup()\n",
    )
    .expect_err("two siblings may define dup_fn: no definition can be selected");
    assert!(err.contains("ambiguous call to `dup_fn`"), "got {err}");
}

/// A glob-re-exporting sibling that ALSO defines the name itself is a definer:
/// with a second definer the name stays ambiguous. The glob filter used to
/// drop it (its own definitions were never scanned), so the JIT silently
/// bound the other sibling while the interpreter ran this one.
#[test]
fn glob_reexporting_sibling_that_defines_the_name_itself_stays_ambiguous() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("lib_c.spl"), "pub fn dup_fn() -> i64:\n    44\n").unwrap();
    let pkg = root.join("ps");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export dup_fn\n").unwrap();
    fs::write(pkg.join("abi_src.spl"), "pub fn abi_only() -> i64:\n    1\n").unwrap();
    fs::write(pkg.join("g.spl"), "pub use ps.abi_src.*\npub fn dup_fn() -> i64:\n    33\n").unwrap();
    fs::write(pkg.join("x.spl"), "pub fn dup_fn() -> i64:\n    77\n").unwrap();

    let err = lower_entry(
        root,
        "use ps.{dup_fn}\nuse lib_c.{dup_fn as c_dup}\n\nfn main() -> i64:\n    dup_fn() + c_dup()\n",
    )
    .expect_err("g.spl and x.spl both define dup_fn: no definition can be selected");
    assert!(err.contains("ambiguous call to `dup_fn`"), "got {err}");
}

/// The same sibling as the only definer resolves to its own definition.
#[test]
fn glob_reexporting_sibling_that_defines_the_name_itself_is_the_definer() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("lib_c.spl"), "pub fn dup_fn() -> i64:\n    44\n").unwrap();
    let pkg = root.join("pt");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("__init__.spl"), "export dup_fn\n").unwrap();
    fs::write(pkg.join("abi_src.spl"), "pub fn abi_only() -> i64:\n    1\n").unwrap();
    fs::write(pkg.join("g.spl"), "pub use pt.abi_src.*\npub fn dup_fn() -> i64:\n    33\n").unwrap();

    let hir = lower_entry(
        root,
        "use pt.{dup_fn}\nuse lib_c.{dup_fn as c_dup}\n\nfn main() -> i64:\n    dup_fn() + c_dup()\n",
    )
    .unwrap_or_else(|e| panic!("`export dup_fn` must resolve to pt/g.spl: {e}"));
    let main = function_text(&hir, "main");
    let g = owner_symbol(&pkg.join("g.spl"), "dup_fn");
    let lib_c = owner_symbol(&root.join("lib_c.spl"), "dup_fn");
    let bare = "Global(\"dup_fn\")";
    assert!(main.contains(&g) || main.contains(bare), "main must call pt/g.spl's dup_fn: {main}");
    assert!(main.contains(&lib_c) || main.contains(bare), "c_dup must call lib_c's dup_fn: {main}");
    assert!(main.contains(&g) || main.contains(&lib_c), "both calls bound one bare body: {main}");
}
