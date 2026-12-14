//! `use lazy` defers module loading on the seed JIT lane.
//!
//! The JIT compiles the whole closure before `main` runs, so it cannot load a
//! module at runtime first use. A `use lazy` whose importer names a name it
//! brings in (alias or source name) is loaded in place, as before. One its
//! importer never names is not flattened, lowered or compiled (an entry-level
//! one is not even parsed), unless its unloaded tree has an effect no name
//! shows (a root function, a foreign `impl` the guard cannot follow, ...) or
//! another kept item names one of its names
//! (source and sibling names included), which reloads the closure eagerly. HIR
//! import loading still reads a NESTED module's lazy target for signature
//! types, and ignores a failure there, as it did before.
//! Bug: doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md

use simple_driver::exec_core::ExecCore;
use std::fs;
use std::path::{Path, PathBuf};

/// Does not parse: any attempt to open+parse it fails the JIT load.
const BROKEN: &str = "fn broken(:\n    this is not ( valid simple\n";

const HEAVY: &str = "pub fn heavy_value(x: i64) -> i64:\n    x * 6\n";

fn write(dir: &Path, name: &str, src: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, src).unwrap();
    path
}

fn run_jit(entry: &Path) -> Result<i32, String> {
    ExecCore::new().run_file_jit(entry)
}

#[test]
fn jit_unused_lazy_import_never_parses_its_module() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_broken.spl", BROKEN);
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy lazy_broken.{broken}\n\nfn main() -> i64:\n    3\n",
    );
    assert_eq!(run_jit(&entry), Ok(3), "an unused lazy import must not be loaded on the JIT lane");
    // The scan reads it as broken (a bracket open at the end), not as an
    // effect: no reload is tried, so nothing parses it and nothing warns.
    let (_, trace) = jit_run(&entry, None);
    assert!(trace.contains("(use lazy deferred)"), "deferred: {trace}");
    assert!(!trace.contains("use lazy scan eager:") && !trace.contains("warning: use lazy"), "no reload, no warning: {trace}");

    // Control: the same import WITHOUT `lazy` is loaded and fails the JIT.
    let eager = write(dir.path(), "eager.spl", "use lazy_broken.{broken}\n\nfn main() -> i64:\n    3\n");
    assert!(run_jit(&eager).is_err(), "eager import of a broken module must fail the JIT load");
}

#[test]
fn jit_nested_lazy_import_its_importer_never_names_is_not_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_broken.spl", BROKEN);
    write(
        dir.path(),
        "mid.spl",
        "use lazy lazy_broken.{broken}\n\npub fn mid_ok() -> i64:\n    5\n",
    );
    let entry = write(dir.path(), "entry.spl", "use mid.{mid_ok}\n\nfn main() -> i64:\n    mid_ok()\n");
    assert_eq!(run_jit(&entry), Ok(5), "a nested lazy import its importer never names must not be loaded");
}

/// Guard: M lazily imports `triple` and never names it, but N (which does
/// not import it) calls it. The flattened JIT closure resolved that call
/// before, so the closure is reloaded eagerly and the result is unchanged.
#[test]
fn jit_deferred_lazy_name_used_by_another_module_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "x.spl", "pub fn triple(v: i64) -> i64:\n    v * 3\n");
    write(dir.path(), "m.spl", "use lazy x.{triple}\n\npub fn m_val() -> i64:\n    1\n");
    write(dir.path(), "m_eager.spl", "use x.{triple}\n\npub fn m_val() -> i64:\n    1\n");
    write(dir.path(), "n.spl", "pub fn n_val() -> i64:\n    triple(4)\n");
    let main = "\n\nfn main() -> i64:\n    m_val() * 100 + n_val()\n";
    let lazy = write(dir.path(), "lazy.spl", &format!("use m.{{m_val}}\nuse n.{{n_val}}{main}"));
    let eager = write(dir.path(), "eager.spl", &format!("use m_eager.{{m_val}}\nuse n.{{n_val}}{main}"));
    assert_eq!(run_jit(&eager), Ok(112), "the eager closure resolves N's call");
    assert_eq!(run_jit(&lazy), Ok(112), "same result as the eager closure");
}

/// Deferring a lazy import changes where its module is first visited when
/// another module imports it eagerly. Same-named functions in two modules must
/// still resolve to their owners, as on the interpreter.
#[test]
fn jit_deferred_lazy_import_keeps_owner_resolution_when_also_imported_eagerly() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "a.spl", "pub fn shared() -> i64:\n    1\n\npub fn helper_a() -> i64:\n    shared()\n");
    write(dir.path(), "c.spl", "pub fn shared() -> i64:\n    2\n\npub fn cval() -> i64:\n    shared()\n");
    write(dir.path(), "b.spl", "use a.{helper_a}\n\npub fn bval() -> i64:\n    helper_a() + 4\n");
    let entry = write(
        dir.path(),
        "entry.spl",
        "use lazy a.{helper_a}\nuse c.{cval}\nuse b.{bval}\n\nfn main() -> i64:\n    cval() * 10 + bval()\n",
    );
    let interpreted = simple_driver::runner::Runner::new().run_file_interpreted(&entry);
    assert_eq!(interpreted, Ok(25), "interpreter ground truth");
    assert_eq!(run_jit(&entry), interpreted, "JIT agrees with the interpreter");
}

#[test]
fn jit_lazy_import_reachable_from_main_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "lazy_heavy.spl", HEAVY);
    write(
        dir.path(),
        "mid.spl",
        "use lazy lazy_heavy.{heavy_value}\n\npub fn mid_on() -> i64:\n    heavy_value(7)\n",
    );
    let nested = write(dir.path(), "nested.spl", "use mid.{mid_on}\n\nfn main() -> i64:\n    mid_on()\n");
    assert_eq!(run_jit(&nested), Ok(42), "a nested lazy import reached from main is loaded");

    let direct = write(
        dir.path(),
        "direct.spl",
        "use lazy lazy_heavy.{heavy_value}\n\nfn main() -> i64:\n    heavy_value(4)\n",
    );
    assert_eq!(run_jit(&direct), Ok(24), "a lazy import used by main is loaded");

    let namespace = write(
        dir.path(),
        "namespace.spl",
        "use lazy lazy_heavy\n\nfn main() -> i64:\n    lazy_heavy.heavy_value(2)\n",
    );
    let eager_namespace = write(
        dir.path(),
        "eager_namespace.spl",
        "use lazy_heavy\n\nfn main() -> i64:\n    lazy_heavy.heavy_value(2)\n",
    );
    assert_eq!(
        run_jit(&namespace),
        run_jit(&eager_namespace),
        "a namespace lazy import used by main behaves like the eager import"
    );
}

const PT: &str = "pub struct Pt:\n    x: i64\n\npub fn pt_make(v: i64) -> Pt:\n    Pt(x: v)\n";

const PT_DBL_IMPL: &str = "impl Pt:\n    fn dbl(self) -> i64:\n        self.x * 2\n";

/// A lazy module that adds an `impl` to a type declared elsewhere has an
/// effect no bound name shows: `main` calls `Pt.dbl` without naming anything
/// the `use lazy` binds. It must still be loaded, as the eager closure is,
/// both when the impl sits in the lazy module itself and one import below it.
#[test]
fn jit_lazy_module_with_foreign_impl_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pt.spl", PT);
    write(
        dir.path(),
        "pt_ext.spl",
        &format!("use pt.{{Pt}}\n\n{PT_DBL_IMPL}\npub fn ext_marker() -> i64:\n    0\n"),
    );
    write(dir.path(), "pt_impl.spl", &format!("use pt.{{Pt}}\n\n{PT_DBL_IMPL}"));
    write(dir.path(), "pt_hop.spl", "use pt_impl.*\n\npub fn hop_marker() -> i64:\n    0\n");
    let main = "\n\nfn main() -> i64:\n    pt_make(4).dbl()\n";
    let eager = write(dir.path(), "eager.spl", &format!("use pt.{{pt_make}}\nuse pt_ext.{{ext_marker}}{main}"));
    let lazy = write(dir.path(), "lazy.spl", &format!("use pt.{{pt_make}}\nuse lazy pt_ext.{{ext_marker}}{main}"));
    let hop = write(dir.path(), "hop.spl", &format!("use pt.{{pt_make}}\nuse lazy pt_hop.{{hop_marker}}{main}"));
    assert_eq!(run_jit(&eager), Ok(8), "the eager closure carries the impl");
    assert_eq!(run_jit(&lazy), Ok(8), "a lazy module with a foreign impl is loaded");
    assert_eq!(run_jit(&hop), Ok(8), "a foreign impl one import below a lazy module is loaded");
}

/// An aliased `use lazy` binds `t3`, but the flattened closure also exposes
/// the source name `triple` and the module's other symbols (`quad`). Another
/// module calling either must still resolve, as with the eager closure, and
/// so must the importer itself calling the source name.
#[test]
fn jit_deferred_lazy_alias_source_and_sibling_names_are_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "x.spl",
        "pub fn triple(v: i64) -> i64:\n    v * 3\n\npub fn quad(v: i64) -> i64:\n    v * 4\n",
    );
    write(dir.path(), "m.spl", "use lazy x.{triple as t3}\n\npub fn m_val() -> i64:\n    1\n");
    write(dir.path(), "m_self.spl", "use lazy x.{triple as t3}\n\npub fn m_val() -> i64:\n    triple(1)\n");
    write(dir.path(), "n_source.spl", "pub fn n_val() -> i64:\n    triple(4)\n");
    write(dir.path(), "n_sibling.spl", "pub fn n_val() -> i64:\n    quad(4)\n");
    let main = "\n\nfn main() -> i64:\n    m_val() * 100 + n_val()\n";
    let source = write(dir.path(), "source.spl", &format!("use m.{{m_val}}\nuse n_source.{{n_val}}{main}"));
    let sibling = write(dir.path(), "sibling.spl", &format!("use m.{{m_val}}\nuse n_sibling.{{n_val}}{main}"));
    let own = write(dir.path(), "own.spl", "use m_self.{m_val}\n\nfn main() -> i64:\n    m_val()\n");
    assert_eq!(run_jit(&source), Ok(112), "another module calling the aliased source name");
    assert_eq!(run_jit(&sibling), Ok(116), "another module calling an unlisted sibling");
    assert_eq!(run_jit(&own), Ok(3), "the importer calling the aliased source name");
}

/// The foreign impl sits behind a comma import (`use a.X, b.Y`) of the lazy
/// module, or in a package sibling that the eager load of a lazy
/// `__init__.spl` pulls in. Both must still be loaded.
#[test]
fn jit_lazy_foreign_impl_behind_comma_import_or_package_sibling_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pt.spl", PT);
    write(
        dir.path(),
        "pt_impl.spl",
        &format!("use pt.{{Pt}}\n\n{PT_DBL_IMPL}\npub fn impl_marker() -> i64:\n    0\n"),
    );
    write(dir.path(), "pt_multi.spl", "use pt.Pt, pt_impl.impl_marker\n\npub fn multi_marker() -> i64:\n    0\n");
    fs::create_dir(dir.path().join("lzpkg")).unwrap();
    write(dir.path(), "lzpkg/__init__.spl", "pub fn lz_base() -> i64:\n    0\n");
    write(
        dir.path(),
        "lzpkg/side.spl",
        &format!("use pt.{{Pt}}\n\n{PT_DBL_IMPL}\npub fn lz_marker() -> i64:\n    0\n"),
    );
    let main = "\n\nfn main() -> i64:\n    pt_make(4).dbl()\n";
    let entry = |name: &str, head: &str| write(dir.path(), name, &format!("{head}{main}"));
    let multi_eager = entry("multi_eager.spl", "use pt.{pt_make}\nuse pt_multi.{multi_marker}");
    let multi_lazy = entry("multi_lazy.spl", "use pt.{pt_make}\nuse lazy pt_multi.{multi_marker}");
    // The package is named so that no kept item's text (owner paths
    // included) mentions it; otherwise the name guard alone reloads.
    let pkg_eager = entry("pkg_eager.spl", "use pt.{pt_make}\nuse lzpkg.{lz_marker}");
    let pkg_lazy = entry("pkg_lazy.spl", "use pt.{pt_make}\nuse lazy lzpkg.{lz_marker}");
    assert_eq!(run_jit(&multi_eager), Ok(8), "the eager closure follows a comma import");
    assert_eq!(run_jit(&multi_lazy), Ok(8), "a foreign impl behind a comma import is loaded");
    assert_eq!(run_jit(&pkg_eager), Ok(8), "the eager closure takes the package sibling");
    assert_eq!(run_jit(&pkg_lazy), Ok(8), "a foreign impl in a lazy package's sibling is loaded");
}

/// A foreign impl is reached only through its methods' names (the guard's
/// assumption). When nothing names them, the lazy module stays deferred: it
/// eagerly imports a module that does not parse, so any load of it fails the
/// run.
#[test]
fn jit_lazy_foreign_impl_nobody_calls_stays_deferred() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pt.spl", PT);
    write(dir.path(), "lazy_broken.spl", BROKEN);
    write(
        dir.path(),
        "qx_ext.spl",
        &format!("use pt.{{Pt}}\nuse lazy_broken.{{broken}}\n\n{PT_DBL_IMPL}\npub fn qx_marker() -> i64:\n    0\n"),
    );
    let entry = write(
        dir.path(),
        "entry.spl",
        "use pt.{pt_make}\nuse lazy qx_ext.{qx_marker}\n\nfn main() -> i64:\n    pt_make(4).x\n",
    );
    assert_eq!(run_jit(&entry), Ok(4), "an uncalled foreign impl does not force the load");
    let (_, trace) = jit_run(&entry, None);
    assert!(
        trace.contains("(use lazy deferred)") && !trace.contains("use lazy scan eager:"),
        "the scan keeps it deferred without asking for a reload: {trace}"
    );
}

/// A trait the lazy module declares gives a foreign type its default
/// methods: `main` calls `Pt.twice`, which only the trait body declares.
#[test]
fn jit_lazy_trait_default_method_on_foreign_type_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "pt.spl", PT);
    write(
        dir.path(),
        "pt_sized.spl",
        "use pt.{Pt}\n\ntrait Sized2:\n    fn base(self) -> i64\n    fn twice(self) -> i64:\n        self.base() * 2\n\nimpl Sized2 for Pt:\n    fn base(self) -> i64:\n        self.x\n\npub fn sized_marker() -> i64:\n    0\n",
    );
    let main = "\n\nfn main() -> i64:\n    pt_make(4).twice()\n";
    let eager = write(dir.path(), "eager.spl", &format!("use pt.{{pt_make}}\nuse pt_sized.{{sized_marker}}{main}"));
    let lazy = write(dir.path(), "lazy.spl", &format!("use pt.{{pt_make}}\nuse lazy pt_sized.{{sized_marker}}{main}"));
    assert_eq!(run_jit(&eager), Ok(8), "the eager closure carries the default method");
    assert_eq!(run_jit(&lazy), Ok(8), "a trait default method on a foreign type is loaded");
}

/// An unused lazy module whose column-0 text the scan cannot read (and that
/// does not parse) must not fail the run: the scan asks for an eager reload,
/// the reload fails, and the deferred closure is kept.
#[test]
fn jit_unused_lazy_module_with_unreadable_top_level_stays_deferred() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "brk.spl", "this is not ( valid simple\n");
    let entry = write(dir.path(), "entry.spl", "use lazy brk.{broken}\n\nfn main() -> i64:\n    3\n");
    assert_eq!(run_jit(&entry), Ok(3), "an unused broken lazy module must not fail the JIT");
    let eager = write(dir.path(), "eager.spl", "use brk.{broken}\n\nfn main() -> i64:\n    3\n");
    assert!(run_jit(&eager).is_err(), "eager import of the broken module fails the JIT load");
}

/// Stdout and (traced) stderr of `simple run <entry>` on the JIT lane.
fn jit_run(entry: &Path, lazy_scan: Option<&str>) -> (String, String) {
    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_simple"));
    match lazy_scan {
        Some(mode) => cmd.env("SIMPLE_LAZY_SCAN", mode),
        None => cmd.env_remove("SIMPLE_LAZY_SCAN"),
    };
    let out = cmd
        .env("SIMPLE_EXECUTION_MODE", "jit")
        .env("SIMPLE_NATIVE_BUILD_RUST_TRACE", "1")
        .arg("run")
        .arg(entry)
        .output()
        .expect("run simple");
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// A bare or `export`ed column-0 `NAME = value` global runs its initializer
/// at load, as a `val` does: one that may run code (a call, directly or on a
/// continuation line, a paren-less static call, a pipe) makes the unused
/// lazy module load, as the eager closure does.
#[test]
fn jit_lazy_module_bare_global_calling_initializer_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    let side = "fn side() -> i64:\n    print \"RAN\"\n    1\n\n";
    let um = "\npub fn um() -> i64:\n    0\n";
    write(dir.path(), "g_one.spl", &format!("{side}G = side()\n{um}"));
    write(dir.path(), "g_cont.spl", &format!("{side}G = [\n    side(),\n]\n{um}"));
    write(dir.path(), "g_export.spl", &format!("{side}export G = side()\n{um}"));
    write(
        dir.path(),
        "g_static.spl",
        &format!("G = Holder.make\nstruct Holder:\n    x: i64\nimpl Holder:\n    static fn make() -> i64:\n        print \"RAN\"\n        1\n{um}"),
    );
    write(
        dir.path(),
        "g_pipe.spl",
        &format!("G = 3 |> sidep\nfn sidep(x: i64) -> i64:\n    print \"RAN\"\n    x\n{um}"),
    );
    // A plain constructor of the module stays a literal, unless a field
    // default runs code when the record is built.
    write(
        dir.path(),
        "g_fdef.spl",
        &format!("{side}struct A:\n    x: i64 = side()\nstruct H:\n    a: A\nG = H(a: A())\n{um}"),
    );
    for module in ["g_one", "g_cont", "g_export", "g_static", "g_pipe", "g_fdef"] {
        let main = "\n\nfn main() -> i64:\n    print \"main\"\n    0\n";
        let eager = write(dir.path(), &format!("{module}_eager.spl"), &format!("use {module}.{{um}}{main}"));
        let lazy = write(dir.path(), &format!("{module}_lazy.spl"), &format!("use lazy {module}.{{um}}{main}"));
        let (want, _) = jit_run(&eager, None);
        let (got, trace) = jit_run(&lazy, None);
        assert!(
            trace.lines().any(|line| line.contains("use lazy scan eager:") && line.contains(&format!("{module}.spl"))),
            "{module}: the scan loads the lazy module eagerly: {trace}"
        );
        // The JIT does not compile `|>`: that run falls back to the
        // interpreter, whose unused `use lazy` stays deferred by design.
        if module != "g_pipe" {
            assert!(want.contains("RAN"), "{module}: the eager closure runs the initializer: {want:?}");
            assert_eq!(got, want, "{module}: the lazy module is loaded like the eager one");
        }
    }
}

/// `SIMPLE_LAZY_SCAN=fast` skips the tree scan (#13923's guard: binding names
/// only). It still defers a plain unused lazy module, and it also defers one
/// the default `full` scan loads eagerly (a calling global initializer, a
/// field default that runs code): there the effect the eager `use` runs is
/// lost. An unknown value warns and means `full`.
#[test]
fn jit_lazy_scan_fast_skips_the_scan_and_defers_what_full_loads() {
    let dir = tempfile::tempdir().unwrap();
    let um = "\npub fn um() -> i64:\n    0\n";
    let side = "fn side() -> i64:\n    print \"RAN\"\n    1\n\n";
    write(dir.path(), "plain.spl", um);
    write(dir.path(), "glob_init.spl", &format!("{side}G = side()\n{um}"));
    write(dir.path(), "fdef.spl", &format!("{side}struct A:\n    x: i64 = side()\nstruct H:\n    a: A\nG = H(a: A())\n{um}"));
    let main = "\n\nfn main() -> i64:\n    print \"main\"\n    0\n";
    let deferred = |trace: &str| trace.contains("(use lazy deferred)");

    let plain = write(dir.path(), "plain_lazy.spl", &format!("use lazy plain.{{um}}{main}"));
    let (out, trace) = jit_run(&plain, Some("fast"));
    assert!(trace.contains("use lazy scan skipped (SIMPLE_LAZY_SCAN=fast)"), "fast skips the scan: {trace}");
    assert!(deferred(&trace) && out.contains("main"), "fast defers the plain module: {trace}");

    for module in ["glob_init", "fdef"] {
        let lazy = write(dir.path(), &format!("{module}_lazy.spl"), &format!("use lazy {module}.{{um}}{main}"));
        let eager = write(dir.path(), &format!("{module}_eager.spl"), &format!("use {module}.{{um}}{main}"));
        let (want, _) = jit_run(&eager, None);
        assert!(want.contains("RAN"), "{module}: the eager closure runs the effect: {want:?}");
        for mode in [Some("full"), None, Some("bogus")] {
            let (out, trace) = jit_run(&lazy, mode);
            assert!(trace.contains("use lazy scan eager:") && out == want, "{module} {mode:?}: loaded eagerly: {out:?} {trace}");
        }
        let (out, trace) = jit_run(&lazy, Some("fast"));
        assert!(deferred(&trace) && !out.contains("RAN"), "{module}: fast keeps it deferred: {out:?} {trace}");
    }
    let (_, trace) = jit_run(&plain, Some("bogus"));
    assert!(trace.contains("SIMPLE_LAZY_SCAN=\"bogus\" is not `full` or `fast`"), "unknown value warns: {trace}");
}

/// An effect reached through `export * from` makes the lazy tree load, as
/// the eager closure does.
#[test]
fn jit_lazy_export_from_effect_is_loaded() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "eff.spl", "fn side() -> i64:\n    print \"RAN\"\n    1\n\nG = side()\n\npub fn effm() -> i64:\n    0\n");
    write(dir.path(), "mid.spl", "export * from eff\n\npub fn um() -> i64:\n    0\n");
    let main = "\n\nfn main() -> i64:\n    print \"main\"\n    0\n";
    let eager = write(dir.path(), "mid_eager.spl", &format!("use mid.{{um}}{main}"));
    let lazy = write(dir.path(), "mid_lazy.spl", &format!("use lazy mid.{{um}}{main}"));
    let (want, _) = jit_run(&eager, None);
    let (got, trace) = jit_run(&lazy, None);
    assert!(want.contains("RAN"), "the eager closure runs the effect: {want:?}");
    assert!(trace.contains("use lazy scan eager:") && trace.contains("eff.spl:5"), "the scan names eff.spl: {trace}");
    assert_eq!(got, want, "the lazy tree is loaded like the eager one");
}

/// An effectful lazy tree next to an unrelated broken unused lazy module:
/// selective reload (#916) loads only `mid` (with `eff.spl`), runs `RAN`,
/// and leaves `brk.spl` deferred without parsing it or printing a warning.
#[test]
fn jit_lazy_selective_reload_loads_effectful_import_without_parsing_unrelated_broken_lazy() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "eff.spl", "fn side() -> i64:\n    print \"RAN\"\n    1\n\nG = side()\n\npub fn effm() -> i64:\n    0\n");
    write(dir.path(), "mid.spl", "export * from eff\n\npub fn um() -> i64:\n    0\n");
    write(dir.path(), "brk.spl", "pub fn um() -> i64:\n    0\n\nfn broken() -> i64:\n    let = = 3\n");
    let entry = write(dir.path(), "z.spl", "use lazy mid.{um}\nuse lazy brk.{um}\n\nfn main() -> i64:\n    print \"main\"\n    0\n");
    let (out, trace) = jit_run(&entry, None);
    assert!(out.contains("RAN") && out.contains("main"), "mid effect ran while brk stayed deferred: {out:?} {trace}");
    assert!(!trace.contains("warning: use lazy:"), "no reload failure warning: {trace}");
    assert!(trace.contains("(use lazy deferred)"), "brk stayed deferred: {trace}");
}

/// Another module naming one deferred `use lazy` reloads only that import
/// (#916) and leaves an unrelated broken `use lazy` deferred and unparsed.
#[test]
fn jit_lazy_selective_reload_when_named_leaves_unrelated_broken_lazy_deferred() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "x.spl", "pub fn triple(v: i64) -> i64:\n    v * 3\n");
    write(dir.path(), "m.spl", "use lazy x.{triple}\n\npub fn m_val() -> i64:\n    1\n");
    write(dir.path(), "n.spl", "pub fn n_val() -> i64:\n    triple(4)\n");
    write(dir.path(), "brk.spl", "pub fn unused_b() -> i64:\n    let = = 3\n");
    let entry = write(
        dir.path(),
        "z.spl",
        "use m.{m_val}\nuse n.{n_val}\nuse lazy brk.{unused_b}\n\nfn main() -> i64:\n    m_val() * 100 + n_val()\n",
    );
    assert_eq!(run_jit(&entry), Ok(112), "selective reload of x succeeds without parsing brk");
}

/// An effectful lazy tree that itself imports a broken module: reloading that
/// import fails on the broken file, so the warning names the effect it loses
/// (`eff.spl`), never the broken file (`brk.spl`).
#[test]
fn jit_lazy_reload_failure_warns_with_the_effect_not_the_broken_file() {
    let dir = tempfile::tempdir().unwrap();
    write(dir.path(), "eff.spl", "fn side() -> i64:\n    print \"RAN\"\n    1\n\nG = side()\n\npub fn effm() -> i64:\n    0\n");
    write(dir.path(), "brk.spl", "pub fn um() -> i64:\n    0\n\nfn broken() -> i64:\n    let = = 3\n");
    write(dir.path(), "mid.spl", "export * from eff\nuse brk.{um as brk_um}\n\npub fn um() -> i64:\n    0\n");
    let entry = write(dir.path(), "z.spl", "use lazy mid.{um}\n\nfn main() -> i64:\n    print \"main\"\n    0\n");
    let (out, trace) = jit_run(&entry, None);
    let warning = trace.lines().find(|line| line.starts_with("warning: use lazy:")).unwrap_or_else(|| panic!("warns: {trace}"));
    let causes = warning.split(" need(s) ").next().unwrap();
    assert!(causes.contains("eff.spl:5") && !causes.contains("brk.spl"), "names eff.spl, not brk.spl: {warning}");
    assert!(out.contains("main") && !out.contains("RAN"), "deferral kept: {out:?}");
}
