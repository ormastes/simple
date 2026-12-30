//! `use lazy` defers module loading on the seed interpreter lane.
//!
//! A lazily imported module is not opened, parsed or evaluated until a name it
//! binds is first used; its top-level initializers then run at that first use.
//! Bug: doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md

use simple_driver::runner::Runner;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};
use std::fs;
use std::path::Path;

/// Does not parse: any attempt to open+parse it fails the run.
const BROKEN: &str = "fn broken(:\n    this is not ( valid simple\n";

/// Top-level initializer with an observable side effect.
const HEAVY: &str = "fn note_init() -> i64:\n    print(\"lazy-init\")\n    7\n\n\
val HEAVY_INIT: i64 = note_init()\npub val HEAVY_CONST: i64 = 35\n\n\
pub class Heavy:\n    v: i64\n\n\
pub enum Shade:\n    Light\n    Dark\n\n\
pub fn heavy_value() -> i64:\n    HEAVY_INIT + HEAVY_CONST\n";

fn write(dir: &Path, name: &str, src: &str) -> std::path::PathBuf {
    let path = dir.join(name);
    fs::write(&path, src).unwrap();
    path
}

fn run_interpreted(entry: &Path) -> Result<i32, String> {
    Runner::new().run_file_interpreted(entry)
}

#[test]
fn unused_lazy_import_never_parses_its_module() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_broken.spl", BROKEN);
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lazy_broken.{broken}\n\nfn main() -> i64:\n    3\n",
    );
    assert_eq!(run_interpreted(&entry), Ok(3), "an unused lazy import must not open its module");

    // Control: the same import WITHOUT `lazy` parses the module and fails.
    let eager = write(
        dir.path(),
        "eager.spl",
        "use lazy_broken.{broken}\n\nfn main() -> i64:\n    3\n",
    );
    assert!(run_interpreted(&eager).is_err(), "eager import of a broken module must fail");
}

#[test]
fn unused_nested_lazy_import_never_parses_its_module() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_broken.spl", BROKEN);
    write(
        dir.path(),
        "mid.spl",
        "use lazy lazy_broken.{broken}\n\npub fn mid_ok() -> i64:\n    5\n",
    );
    let entry = write(dir.path(), "entry.spl", "use mid.{mid_ok}\n\nfn main() -> i64:\n    mid_ok()\n");
    assert_eq!(run_interpreted(&entry), Ok(5));
}

#[test]
fn first_use_of_broken_lazy_module_reports_its_error() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_broken.spl", BROKEN);
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lazy_broken.{broken}\n\nfn main() -> i64:\n    broken()\n",
    );
    assert!(run_interpreted(&entry).is_err(), "first use must surface the module's load failure");
}

#[test]
fn lazy_module_initializes_at_first_use() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_heavy.spl", HEAVY);
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lazy_heavy.{heavy_value}\n\nfn main() -> i64:\n    print(\"before\")\n    \
val v = heavy_value()\n    print(\"after\")\n    v\n",
    );
    rt_capture_stdout_start();
    let result = run_interpreted(&entry);
    let out = rt_capture_stdout_stop();
    assert_eq!(result, Ok(42));
    let lines: Vec<&str> = out.lines().filter(|l| ["before", "lazy-init", "after"].contains(l)).collect();
    assert_eq!(lines, vec!["before", "lazy-init", "after"], "init runs once, at first use; got {out:?}");
}

#[test]
fn lazy_import_binds_values_types_enums_namespaces_and_globs() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_heavy.spl", HEAVY);
    let kinds = write(
        dir.path(),
        "kinds.spl",
        "use lazy lazy_heavy.{HEAVY_CONST, Heavy, Shade}\n\nfn main() -> i64:\n    \
val h = Heavy(v: 5)\n    var r = HEAVY_CONST + h.v\n    match Shade.Dark:\n        \
Shade.Dark: r = r + 2\n        Shade.Light: r = r + 100\n    r\n",
    );
    assert_eq!(run_interpreted(&kinds), Ok(42));
    let ns = write(
        dir.path(),
        "ns.spl",
        "use lazy lazy_heavy\n\nfn main() -> i64:\n    lazy_heavy.heavy_value()\n",
    );
    assert_eq!(run_interpreted(&ns), Ok(42));
    let glob = write(dir.path(), "glob.spl", "use lazy lazy_heavy.*\n\nfn main() -> i64:\n    heavy_value()\n");
    assert_eq!(run_interpreted(&glob), Ok(42));
}

#[test]
fn lazy_module_globals_keep_one_identity_after_load() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "lazy_counter.spl",
        "pub var counter: i64 = 0\n\npub fn bump():\n    counter = counter + 1\n\n\
pub fn get_counter() -> i64:\n    counter\n",
    );
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lazy_counter.{counter, bump, get_counter}\n\nfn main() -> i64:\n    bump()\n    \
bump()\n    get_counter() * 10 + counter\n",
    );
    assert_eq!(run_interpreted(&entry), Ok(22));
}

/// A write through a lazily imported global must reach the owning module's
/// storage, not an importer-side copy (the d312b8e4253 failure class, see
/// doc/08_tracking/bug/seed_interp_defer_lazy_imports_module_globals_2026-07-24.md).
#[test]
fn write_through_lazy_imported_global_reaches_owner() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "g_writer.spl",
        "pub var items: [i64] = []\n\npub fn add_item(x: i64):\n    items.push(x)\n\n\
pub fn item_count() -> i64:\n    items.len()\n",
    );
    write(
        dir.path(),
        "g_reader.spl",
        "use lazy g_writer.{items, add_item}\n\npub fn reader_run() -> i64:\n    add_item(1)\n    \
add_item(2)\n    items.len()\n",
    );
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy g_writer.{items, add_item, item_count}\n\nfn main() -> i64:\n    add_item(5)\n    \
add_item(6)\n    items.push(7)\n    items.len() * 10 + item_count()\n",
    );
    // The entry frame first used `add_item` (a call), then wrote `items` in
    // the same frame: the owner must see all 3 items (33, not 32).
    assert_eq!(run_interpreted(&entry), Ok(33));
    let nested = write(dir.path(), "nested.spl", "use g_reader.{reader_run}\n\nfn main() -> i64:\n    reader_run()\n");
    assert_eq!(run_interpreted(&nested), Ok(2));
}

/// Each importer's own `use lazy` decides what a name means for it: two
/// modules lazily importing a same-named function from different modules
/// each call their own.
#[test]
fn lazy_names_bind_per_importer() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "mk_a.spl", "pub fn make() -> i64:\n    1\n");
    write(dir.path(), "mk_b.spl", "pub fn make() -> i64:\n    2\n");
    write(dir.path(), "mk_x.spl", "use lazy mk_a.{make}\n\npub fn x_make() -> i64:\n    make()\n");
    write(dir.path(), "mk_y.spl", "use lazy mk_b.{make}\n\npub fn y_make() -> i64:\n    make()\n");
    let same_name = write(
        dir.path(),
        "same_name.spl",
        "use mk_x.{x_make}\nuse mk_y.{y_make}\n\nfn main() -> i64:\n    x_make()\n    y_make() * 10 + x_make()\n",
    );
    assert_eq!(run_interpreted(&same_name), Ok(21));
}

#[test]
fn second_lazy_importer_writes_reach_the_owner() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "g_writer.spl",
        "pub var items: [i64] = []\n\npub fn add_item(x: i64):\n    items.push(x)\n\n\
pub fn item_count() -> i64:\n    items.len()\n",
    );
    write(dir.path(), "g_second.spl", "use lazy g_writer.{items}\n\npub fn second_push():\n    items.push(3)\n");
    let second = write(
        dir.path(),
        "second.spl",
        "use g_writer.{add_item, item_count}\nuse g_second.{second_push}\n\n\
fn main() -> i64:\n    add_item(1)\n    second_push()\n    item_count()\n",
    );
    assert_eq!(run_interpreted(&second), Ok(2), "the second importer's push reaches the owner");
}

/// A first use that is an assignment target (`=`, `+=`, indexed) writes the
/// owner's storage, not an importer-local copy.
#[test]
fn lazy_assignment_targets_write_the_owner() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "a_owner.spl",
        "pub var counter: i64 = 0\npub var items: [i64] = []\n\npub fn add_item(x: i64):\n    items.push(x)\n\n\
pub fn bump():\n    counter = counter + 1\n\npub fn probe() -> i64:\n    counter * 10 + items[0]\n",
    );
    let cases = [
        ("a_set", "counter = 5", 51),
        ("a_inc", "counter += 1", 21),
        ("a_idx", "items[0] = 9", 19),
    ];
    // Write every module before the first run: a module created after a run
    // in the same thread does not resolve (filed under Still open).
    let mut entries = Vec::new();
    for (module, body, expected) in cases {
        write(
            dir.path(),
            &format!("{module}.spl"),
            &format!("use lazy a_owner.{{counter, items}}\n\npub fn sec():\n    {body}\n"),
        );
        let entry = write(
            dir.path(),
            &format!("entry_{module}.spl"),
            &format!(
                "use a_owner.{{add_item, bump, probe}}\nuse {module}.{{sec}}\n\n\
fn main() -> i64:\n    add_item(1)\n    bump()\n    sec()\n    probe()\n"
            ),
        );
        entries.push((entry, body, expected));
    }
    for (entry, body, expected) in entries {
        assert_eq!(run_interpreted(&entry), Ok(expected), "{body}");
    }
}

/// `lm_broken`: its functions register, then its top-level initializer fails.
const BROKEN_INIT: &str = "print(\"broken-init\")\npub fn bf() -> i64:\n    1\npub val BX = undefined_thing_zz()\n";

/// A failing top-level initializer fails the first use with the real error,
/// as the eager import fails the run; its top-level statements run first.
#[test]
fn lazy_top_level_init_error_fails_at_first_use() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_broken.spl", BROKEN_INIT);
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lm_broken.{bf}\n\nfn main() -> i64:\n    print(\"first\")\n    bf()\n",
    );
    let eager = write(dir.path(), "eager.spl", "use lm_broken.{bf}\n\nfn main() -> i64:\n    bf()\n");
    rt_capture_stdout_start();
    let lazy = run_interpreted(&entry);
    let out = rt_capture_stdout_stop();
    let err = lazy.expect_err("a failing lazy initializer must fail the first use");
    assert!(err.contains("undefined_thing_zz"), "real init error, got {err:?}");
    let lines: Vec<&str> = out.lines().filter(|l| ["first", "broken-init"].contains(l)).collect();
    assert_eq!(lines, vec!["first", "broken-init"], "top-level code runs at first use; got {out:?}");
    let eager_err = run_interpreted(&eager).expect_err("eager import of the same module fails");
    assert!(eager_err.contains("undefined_thing_zz"), "eager control, got {eager_err:?}");
}

/// Top-level statements of a lazily imported module run at first use, once.
#[test]
fn lazy_top_level_statements_run_once_at_first_use() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_glob.spl", "print(\"glob-init\")\npub fn gfn() -> i64:\n    7\n");
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lm_glob.*\n\nfn main() -> i64:\n    print(\"start\")\n    val a = gfn()\n    gfn() + a\n",
    );
    rt_capture_stdout_start();
    let result = run_interpreted(&entry);
    let out = rt_capture_stdout_stop();
    assert_eq!(result, Ok(14));
    let lines: Vec<&str> = out.lines().filter(|l| ["start", "glob-init"].contains(l)).collect();
    assert_eq!(lines, vec!["start", "glob-init"], "got {out:?}");
}

/// Every later use of a name whose lazy load failed reports the SAME error
/// (named and glob forms), never "not found" and never a silent success.
#[test]
fn failed_lazy_load_reports_the_same_error_at_every_use() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_broken.spl", BROKEN_INIT);
    write(dir.path(), "lm_parsebad.spl", "pub fn pb() -> i64:\n    1 +\n");
    let spec = write(
        dir.path(),
        "twice_spec.spl",
        &[
            "use std.spec.*",
            "use lazy lm_parsebad.{pb}",
            "use lazy lm_broken.{bf}",
            "use lazy lm_broken.{BX}",
            "use lazy lm_broken_glob.*",
            "",
            "describe \"fail twice\":",
            "    it \"pb one\":",
            "        expect(pb()).to_equal(1)",
            "    it \"pb two\":",
            "        expect(pb()).to_equal(1)",
            "    it \"bf one\":",
            "        expect(bf()).to_equal(1)",
            "    it \"bf two\":",
            "        expect(bf()).to_equal(1)",
            "    it \"bx\":",
            "        expect(BX).to_equal(1)",
            "    it \"glob one\":",
            "        expect(gbf()).to_equal(1)",
            "    it \"glob two\":",
            "        expect(gbf()).to_equal(1)",
            "",
        ]
        .join("\n"),
    );
    write(dir.path(), "lm_broken_glob.spl", "pub fn gbf() -> i64:\n    1\npub val GX = undefined_glob_zz()\n");
    let output = std::process::Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .env("SIMPLE_EXECUTION_MODE", "interpret")
        .arg("run")
        .arg(&spec)
        .output()
        .expect("spawn simple run");
    let out = String::from_utf8_lossy(&output.stdout).to_string() + &String::from_utf8_lossy(&output.stderr);
    assert!(out.contains("7 examples, 7 failures"), "every use fails; got {out}");
    assert_eq!(out.matches("Cannot parse module").count(), 2, "parse error twice; got {out}");
    assert_eq!(out.matches("`undefined_thing_zz` not found").count(), 3, "init error thrice; got {out}");
    assert_eq!(out.matches("`undefined_glob_zz` not found").count(), 2, "glob init error twice; got {out}");
    assert!(!out.contains("`pb` not found") && !out.contains("`BX` not found"), "got {out}");
    assert_eq!(out.matches("broken-init").count(), 1, "half-finished init never re-runs; got {out}");
}

fn project_root() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap()
}

/// An isolated worker thread gets the pending lazy table, so a first use on
/// the worker loads the module there.
#[test]
fn lazy_first_use_on_isolated_worker() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_helper.spl", "fn helper() -> i64:\n    2\npub fn lf() -> i64:\n    helper() * 10\n");
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lm_helper.{lf}\nextern fn rt_thread_spawn_isolated<F, D>(closure: F, data: D) -> i64\n\
extern fn rt_thread_join(handle: i64) -> i64?\n\nfn main() -> i64:\n    \
val h = rt_thread_spawn_isolated(\\x: lf() + x, 3)\n    rt_thread_join(h) ?? -1\n",
    );

    // Spawned through another module (as `std.concurrent.thread` does): the
    // worker body still resolves through the closure's module's lazy imports.
    write(
        dir.path(),
        "spawner.spl",
        "extern fn rt_thread_spawn_isolated<F, D>(closure: F, data: D) -> i64\n\
extern fn rt_thread_join(handle: i64) -> i64?\n\npub fn run_on_worker(f: fn(i64) -> i64) -> i64:\n    \
val h = rt_thread_spawn_isolated(f, 3)\n    rt_thread_join(h) ?? -1\n",
    );
    let via = write(
        dir.path(),
        "via.spl",
        "use lazy lm_helper.{lf}\nuse spawner.{run_on_worker}\n\nfn main() -> i64:\n    run_on_worker(\\x: lf() + x)\n",
    );
    // Every module is written before the first run (see Still open).
    assert_eq!(run_interpreted(&entry), Ok(23));
    assert_eq!(run_interpreted(&via), Ok(23));
}

/// A typo does not load (and initialize) another module's pending glob, but
/// a name another module imports lazily BY NAME resolves, as it does eagerly.
#[test]
fn lazy_fallback_matches_eager_visibility() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_glob.spl", "print(\"glob-init\")\npub fn gfn() -> i64:\n    7\n");
    write(dir.path(), "lm_helper.spl", "pub fn lf() -> i64:\n    20\n");
    write(dir.path(), "x_glob.spl", "use lazy lm_glob.*\n\npub fn xg() -> i64:\n    1\n");
    write(dir.path(), "x_named.spl", "use lazy lm_helper.{lf}\n\npub fn xf() -> i64:\n    1\n");
    let typo = write(dir.path(), "typo.spl", "use x_glob.{xg}\n\nfn main() -> i64:\n    gfx()\n");
    let cross = write(dir.path(), "cross.spl", "use x_named.{xf}\n\nfn main() -> i64:\n    lf()\n");
    rt_capture_stdout_start();
    let typo_result = run_interpreted(&typo);
    let out = rt_capture_stdout_stop();
    assert!(typo_result.expect_err("typo").contains("gfx"));
    assert!(!out.contains("glob-init"), "another importer's glob must not load; got {out:?}");
    // Same as the eager lane (and the default JIT lane): x_named's import of
    // `lf` makes it visible to the entry.
    assert_eq!(run_interpreted(&cross), Ok(20));
}

/// A module the entry imports eagerly and a lazy module also imports runs its
/// top-level code once, not again inside the lazy first-use load.
#[test]
fn shared_eager_dependency_initializes_once() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_shared.spl", "print(\"shared-init\")\npub fn sf() -> i64:\n    4\n");
    write(dir.path(), "lm_uses_s.spl", "use lm_shared.{sf}\n\npub fn uses_s() -> i64:\n    sf() + 1\n");
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lm_shared.{sf}\nuse lazy lm_uses_s.{uses_s}\n\nfn main() -> i64:\n    sf() * 10 + uses_s()\n",
    );
    rt_capture_stdout_start();
    let result = run_interpreted(&entry);
    let out = rt_capture_stdout_stop();
    assert_eq!(result, Ok(45));
    assert_eq!(out.matches("shared-init").count(), 1, "got {out:?}");
}

/// Run a spec file through the `simple` binary on the interpreter lane and
/// return stdout + stderr.
fn run_spec(spec: &Path) -> String {
    let output = std::process::Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .env("SIMPLE_EXECUTION_MODE", "interpret")
        .arg("run")
        .arg(spec)
        .output()
        .expect("spawn simple run");
    String::from_utf8_lossy(&output.stdout).to_string() + &String::from_utf8_lossy(&output.stderr)
}

fn spec_source(lines: &[&str]) -> String {
    let mut src = lines.join("\n");
    src.push('\n');
    src
}

/// One importer's use-list error (a private name) is that importer's error:
/// it must not poison another importer's lazy import of the same module, in
/// either order, and the module's init runs once.
#[test]
fn importer_use_list_error_does_not_poison_other_importers() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_m.spl", "print(\"m-init\")\nfn _priv_f() -> i64:\n    9\npub fn real() -> i64:\n    1\n");
    write(dir.path(), "lm_pa.spl", "use lazy lm_m.{_priv_f}\n\npub fn pa() -> i64:\n    _priv_f()\n");
    for (name, first, second) in [("priv_first", "pa", "real"), ("real_first", "real", "pa")] {
        let spec = write(
            dir.path(),
            &format!("{name}_spec.spl"),
            &spec_source(&[
                "use std.spec.*",
                "use lm_pa.{pa}",
                "use lazy lm_m.{real}",
                "",
                "describe \"use-list errors stay with their importer\":",
                &format!("    it \"{first}\":"),
                &format!("        expect({first}()).to_equal(1)"),
                &format!("    it \"{second}\":"),
                &format!("        expect({second}()).to_equal(1)"),
            ]),
        );
        let out = run_spec(&spec);
        assert!(out.contains("2 examples, 1 failure"), "{name}: only pa() fails; got {out}");
        assert!(out.contains("_priv_f"), "{name}: pa() reports the private-name error; got {out}");
        assert_eq!(out.matches("m-init").count(), 1, "{name}: lm_m initializes once; got {out}");
    }
}

/// A lazy module's EAGER dependency whose init fails: the dependency's init
/// runs once, and the dependent module fails at its first use instead of
/// being usable half-initialized, as the eager lane fails the run.
#[test]
fn failing_eager_dependency_of_a_lazy_module_inits_once_and_fails() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_broken.spl", BROKEN_INIT);
    write(dir.path(), "lm_y.spl", "use lm_broken.{bf}\n\npub fn yf() -> i64:\n    2\n");
    let spec = write(
        dir.path(),
        "dep_spec.spl",
        &spec_source(&[
            "use std.spec.*",
            "use lazy lm_broken.{bf}",
            "use lazy lm_y.{yf}",
            "",
            "describe \"failing dependency\":",
            "    it \"bf\":",
            "        expect(bf()).to_equal(1)",
            "    it \"yf\":",
            "        expect(yf()).to_equal(2)",
        ]),
    );
    let out = run_spec(&spec);
    assert!(out.contains("2 examples, 2 failures"), "yf() must fail too; got {out}");
    assert_eq!(out.matches("`undefined_thing_zz` not found").count(), 2, "got {out}");
    assert_eq!(out.matches("broken-init").count(), 1, "dependency init runs once; got {out}");
}

/// `use lazy pkg.nsmod` binds the namespace, and a bare call of one of its
/// functions resolves on first use, as the eager import makes it visible
/// (shape of src/lib/nogc_async_mut/mcp/main_lazy.spl).
#[test]
fn namespace_lazy_import_resolves_bare_calls() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("pkg")).unwrap();
    write(&dir.path().join("pkg"), "nsmod.spl", "pub fn nsf() -> i64:\n    5\n");
    let entry = write(dir.path(), "entry.spl", "use lazy pkg.nsmod\n\nfn main() -> i64:\n    nsf()\n");
    assert_eq!(run_interpreted(&entry), Ok(5));
}

/// A lazy init error is positioned at the failing top-level item of the
/// module (line 3), as the eager lane reports it, not at the caller's line.
#[test]
fn lazy_init_error_points_at_the_module_line() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_line.spl", "pub fn lf2() -> i64:\n    1\npub val LX = undefined_line_zz()\n");
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lm_line.{lf2}\n\nfn main() -> i64:\n    print(\"a\")\n    print(\"b\")\n    lf2()\n",
    );
    let err = run_interpreted(&entry).expect_err("init fails");
    assert!(err.contains("lm_line.spl:3:"), "line 3 of the module; got {err:?}");
}

/// A lazy module's unused import that does not resolve is tolerated, as the
/// eager lane tolerates it: only a dependency whose OWN evaluation failed
/// fails its lazy importer (see the failing-dependency test above).
#[test]
fn unresolvable_unused_import_in_a_lazy_module_is_tolerated_like_eager() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lm_t.spl", "use nonexistent_zz_mod.{ghost}\n\npub fn tf() -> i64:\n    9\n");
    let eager = write(dir.path(), "t_eager.spl", "use lm_t.{tf}\n\nfn main() -> i64:\n    tf()\n");
    let lazy = write(dir.path(), "t_lazy.spl", "use lazy lm_t.{tf}\n\nfn main() -> i64:\n    tf()\n");
    assert_eq!(run_interpreted(&eager), Ok(9));
    assert_eq!(run_interpreted(&lazy), Ok(9));
}

/// Exit code of `simple run <entry>` on the interpreter lane from the repo root.
fn run_exit_code(entry: &Path) -> Option<i32> {
    std::process::Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .env("SIMPLE_EXECUTION_MODE", "interpret")
        .arg("run")
        .arg(entry)
        .output()
        .expect("spawn simple run")
        .status
        .code()
}

/// Real consumer (cli_lint_commands.spl, run_commands.spl, ...): a lazy import
/// of compiler.tools.fix.main, whose dependency graph carries private-name
/// use-list errors the eager lane tolerates, behaves exactly like the eager one.
#[test]
fn lazy_import_of_fix_main_matches_eager() {
    let dir = tempfile::tempdir().unwrap();
    let body = "\n\nfn main() -> i64:\n    val fixes = collect_fixes_from_source(\"x.spl\", \"val x = 1\")\n    fixes.len() + 100\n";
    let eager = write(dir.path(), "fix_eager.spl", &format!("use compiler.tools.fix.main.{{collect_fixes_from_source}}{body}"));
    let lazy = write(dir.path(), "fix_lazy.spl", &format!("use lazy compiler.tools.fix.main.{{collect_fixes_from_source}}{body}"));
    assert_eq!(run_exit_code(&eager), Some(100));
    assert_eq!(run_exit_code(&lazy), Some(100));
}

/// A lazily imported callee's first call loads the module and dispatches
/// again; a side-effecting argument (`xs[c.next_byte() - 6]`) still runs
/// exactly once (seed_call_arg_double_eval_after_overload_probe_2026-11-28).
#[test]
fn lazy_callee_first_call_evaluates_a_side_effecting_argument_once() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "lm_ctr.spl",
        "pub class Ctr:\n    calls: i64\n\n    me fn next_byte() -> i64:\n        self.calls = self.calls + 1\n        val b: u8 = 7\n        b\n",
    );
    write(dir.path(), "lm_take.spl", "pub fn take_tag(tag: i64) -> i64:\n    tag\n");
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lm_ctr.{Ctr}\nuse lazy lm_take.{take_tag}\n\nfn main() -> i64:\n    val c = Ctr(calls: 0)\n    val xs: [i64] = [5, 6, 7]\n    val got = take_tag(xs[c.next_byte() - 6])\n    c.calls * 100 + got\n",
    );
    // calls == 1 and got == 6.
    assert_eq!(run_interpreted(&entry), Ok(106));
}

/// A package `__init__.spl` load preloads its siblings with strict lazy init
/// suspended. A sibling that already failed earlier is refused there; that
/// refusal must not count as a failure event for the importer, so a use-list
/// or resolution error on the same `__init__` load stays lenient, as on the
/// eager lane.
#[test]
fn init_preload_of_failed_sibling_keeps_importer_lenient() {
    let dir = tempfile::tempdir().unwrap();
    let pkg = dir.path().join("pkg_lc");
    fs::create_dir(&pkg).unwrap();
    write(&pkg, "__init__.spl", "export bad_fn, ghost_zz\n");
    write(&pkg, "bad.spl", "pub fn bad_fn() -> i64:\n    1\npub fn ghost_zz() -> i64:\n    5\npub val BAD_X = undefined_sib_zz()\n");
    write(&pkg, "ok.spl", "pub fn ok_fn() -> i64:\n    2\n");
    write(
        dir.path(),
        "lm_i.spl",
        "use pkg_lc.ghost_zz\n\npub fn ifn() -> i64:\n    3\n",
    );
    let spec = write(
        dir.path(),
        "init_preload_spec.spl",
        &spec_source(&[
            "use std.spec.*",
            "use lazy pkg_lc.bad.{bad_fn}",
            "use lazy lm_i.{ifn}",
            "",
            "describe \"init preload\":",
            "    it \"sibling fails first\":",
            "        expect(bad_fn()).to_equal(1)",
            "    it \"importer stays lenient\":",
            "        expect(ifn()).to_equal(3)",
        ]),
    );
    let out = run_spec(&spec);
    assert!(out.contains("2 examples, 1 failure"), "only the broken sibling fails; got {out}");
    assert!(out.contains("undefined_sib_zz"), "sibling error reported; got {out}");
}

/// A module whose public functions reach every kind of definition of their own
/// module and, through an import, a private helper of a third module.
const INIT_HELPERS: &str = "use init_dep.{dep_pub}\n\n\
struct Box:\n    n: i64\n\n    static fn make(n: i64) -> Box:\n        Box(n: _wrap(n))\n\n    fn get() -> i64:\n        _wrap(self.n)\n\n\
fn _wrap(n: i64) -> i64:\n    n + 1\n\n\
fn _apply(f: fn(i64) -> i64, n: i64) -> i64:\n    f(n)\n\n\
pub fn b_plain(n: i64) -> i64:\n    _wrap(n)\n\n\
pub fn b_other_pub(n: i64) -> i64:\n    b_plain(n)\n\n\
pub fn b_import(n: i64) -> i64:\n    dep_pub(n)\n\n\
pub fn b_fn_value(n: i64) -> i64:\n    _apply(_wrap, n)\n\n\
pub fn b_static(n: i64) -> i64:\n    Box.make(n).n\n\n\
pub fn b_method(n: i64) -> i64:\n    val b = Box(n: n)\n    b.get()\n\n\
pub fn b_ufcs(n: i64) -> i64:\n    n._wrap()\n\n\
pub fn b_pipe(n: i64) -> i64:\n    n |> _wrap\n";

const INIT_DEP: &str = "fn _dep_hidden(n: i64) -> i64:\n    n * 2\n\npub fn dep_pub(n: i64) -> i64:\n    _dep_hidden(n)\n";

/// A global initializer of a module loaded at first use (`use lazy`, or a
/// `use` inside a function) calls an imported function. That function's body
/// must reach the definitions of ITS OWN module. The initializer used to run
/// with a function table of only the names the loading module imports, so every
/// helper was "function `_wrap` not found" -- raised for `use lazy`, swallowed
/// (the global stayed unbound) for a function-scope `use`.
#[test]
fn deferred_module_initializer_reaches_helpers_of_the_imported_function() {
    for shape in ["plain", "other_pub", "import", "fn_value", "static", "method", "ufcs", "pipe"] {
        for (how, entry_src) in [
            ("use lazy", "use lazy init_svc.{svc_value}\n\nfn main() -> i64:\n    svc_value()\n"),
            ("use in a function", "fn main() -> i64:\n    use init_svc.{svc_value}\n    svc_value()\n"),
        ] {
            let dir = tempfile::tempdir().unwrap();
            write(dir.path(), "init_dep.spl", INIT_DEP);
            write(dir.path(), "init_helpers.spl", INIT_HELPERS);
            write(
                dir.path(),
                "init_svc.spl",
                &format!(
                    "use init_helpers.{{b_{shape}}}\n\nvar SVC: i64 = b_{shape}(1)\n\npub fn svc_value() -> i64:\n    SVC\n"
                ),
            );
            let entry = write(dir.path(), "entry.spl", entry_src);
            // One process per case: `Box` of an earlier directory stays registered.
            assert_eq!(run_exit_code(&entry), Some(2), "{shape} through `{how}`");
        }
    }
}

/// The initializer sees every loaded function, but a same-named private helper
/// of the loading module and of the imported one stay apart, and `main` of the
/// entry is not the `main` of the loaded module.
#[test]
fn deferred_module_initializer_keeps_same_named_helpers_apart() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "init_far.spl",
        "fn _pick() -> i64:\n    30\n\npub fn far() -> i64:\n    _pick()\n",
    );
    write(
        dir.path(),
        "init_near.spl",
        "use init_far.{far}\n\nfn _pick() -> i64:\n    4\n\nfn main() -> i64:\n    1\n\n\
         var OWN: i64 = _pick()\nvar FAR: i64 = far()\nvar OWN_MAIN: i64 = main()\n\n\
         pub fn near() -> i64:\n    OWN + FAR + OWN_MAIN + _pick()\n",
    );
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy init_near.{near}\n\nfn _pick() -> i64:\n    100\n\nfn main() -> i64:\n    near()\n",
    );
    assert_eq!(run_interpreted(&entry), Ok(39));
}

/// The entry imports a struct whose statics are in a separate `impl` block; a
/// module loaded at first use calls such a static from a global initializer.
/// It was "unknown static method empty on class Reg". A second module's
/// same-named struct keeps its own static.
#[test]
fn deferred_module_initializer_calls_a_static_of_an_impl_block() {
    let dir = tempfile::tempdir().unwrap();
    let reg = |n: i64| {
        format!(
            "struct Reg:\n    n: i64\n\nimpl Reg:\n    static fn empty(n: i64) -> Reg:\n        Reg(n: n + {n})\n\n    fn get() -> i64:\n        self.n\n"
        )
    };
    write(dir.path(), "reg_a.spl", &reg(1));
    write(dir.path(), "reg_b.spl", &reg(20));
    for m in ["a", "b"] {
        write(
            dir.path(),
            &format!("reg_svc_{m}.spl"),
            &format!("use reg_{m}.{{Reg}}\n\nvar R: Reg = Reg.empty(1)\n\npub fn value_{m}() -> i64:\n    R.get()\n"),
        );
    }
    let one = write(
        dir.path(),
        "one.spl",
        "use reg_a.{Reg}\nuse lazy reg_svc_a.{value_a}\n\nfn main() -> i64:\n    value_a() + Reg.empty(4).get()\n",
    );
    assert_eq!(run_exit_code(&one), Some(7));
    let two = write(
        dir.path(),
        "two.spl",
        "use reg_a.{Reg}\nuse reg_b.{Reg as RegB}\nuse lazy reg_svc_a.{value_a}\nuse lazy reg_svc_b.{value_b}\n\n\
         fn main() -> i64:\n    value_a() + value_b() + Reg.empty(4).get() + RegB.empty(4).get()\n",
    );
    assert_eq!(run_exit_code(&two), Some(2 + 21 + 5 + 24));
}

/// An initializer may call its own module's `main` when the entry has none,
/// and that `main` still does not become the program entry.
#[test]
fn deferred_module_initializer_calls_its_own_main() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "init_main.spl",
        "fn main() -> i64:\n    print(\"init-main\")\n    1\n\nvar M: i64 = main()\n\npub fn value() -> i64:\n    M\n",
    );
    let entry = write(dir.path(), "entry.spl", "use lazy init_main.{value}\n\nprint(\"got {value()}\")\n");
    let output = std::process::Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .env("SIMPLE_EXECUTION_MODE", "interpret")
        .arg("run")
        .arg(&entry)
        .output()
        .expect("spawn simple run");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.matches("init-main").count(), 1, "{stdout}");
    assert!(stdout.contains("got 1"), "{stdout}");
}
