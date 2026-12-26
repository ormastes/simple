//! Per-module object cache keying: a module's cached object must be reused
//! across changes that cannot affect its bytes, and must be rebuilt across
//! changes that can.
//!
//! Incident (2026-10-19): the per-module key folded a digest of the ENTIRE
//! closure's import map (`GlobalBuildFingerprint.layout`), so a two-file
//! body-only edit in the compiler tree relinked Stage 2 with
//! `compiled=1367 reused=0`, and dropping one `use std.math` import in a
//! Phase 4 full-CLI build gave `0 cached, 2769 to compile`. The r13 -> r14
//! manifests of that lane differ ONLY in `layout=`; producer, target, opt and
//! scope were identical, so this was purely a keying granularity defect.
//!
//! These tests pin both directions on a tiny multi-module archive build:
//! reuse where the module cannot observe the change, rebuild where it can,
//! and -- the oracle -- a reused object is byte-identical to the object a cold
//! build of the same world produces.

use super::{NativeBuildConfig, NativeBuildResult, NativeProjectBuilder};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

const PROV_BASE: &str = "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\nfn provide() -> i64:\n    return 11\n";
const CONS: &str = "use prov.{make_pt, provide, Pt}\n\nfn consume() -> i64:\n    val p: Pt = make_pt()\n    return (provide() + p.y) as i64\n";
const OTHER: &str = "fn other_value() -> i64:\n    return 5\n";

pub(super) struct Fixture {
    temp: tempfile::TempDir,
    src: PathBuf,
}

impl Fixture {
    pub(super) fn new(files: &[(&str, &str)]) -> Self {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        fs::create_dir_all(&src).unwrap();
        let fixture = Fixture { temp, src };
        for (name, body) in files {
            fixture.write(name, body);
        }
        fixture
    }

    fn write(&self, name: &str, body: &str) {
        fs::write(self.src.join(format!("{name}.spl")), body).unwrap();
    }

    fn remove(&self, name: &str) {
        fs::remove_file(self.src.join(format!("{name}.spl"))).unwrap();
    }

    fn cache_dir(&self, tag: &str) -> PathBuf {
        self.temp.path().join(format!("cache-{tag}"))
    }

    fn archive(&self, tag: &str) -> PathBuf {
        self.temp.path().join(format!("lib{tag}.a"))
    }

    pub(super) fn build(&self, tag: &str) -> NativeBuildResult {
        self.try_build(tag).expect("native archive build failed")
    }

    pub(super) fn try_build(&self, tag: &str) -> Result<NativeBuildResult, String> {
        NativeProjectBuilder::new(self.temp.path().to_path_buf(), self.archive(tag))
            .config(NativeBuildConfig {
                emit_archive: true,
                incremental: true,
                parallel: false,
                no_mangle: false,
                backend: "cranelift".to_string(),
                num_threads: Some(1),
                cache_dir: Some(self.cache_dir(tag)),
                ..NativeBuildConfig::default()
            })
            .source_dir(self.src.clone())
            .build()
    }

    fn build_with_entry(&self, tag: &str, entry: &str) -> NativeBuildResult {
        NativeProjectBuilder::new(self.temp.path().to_path_buf(), self.archive(tag))
            .config(NativeBuildConfig {
                emit_archive: true,
                incremental: true,
                parallel: false,
                no_mangle: false,
                backend: "cranelift".to_string(),
                num_threads: Some(1),
                cache_dir: Some(self.cache_dir(tag)),
                ..NativeBuildConfig::default()
            })
            .source_dir(self.src.clone())
            .entry_file(self.src.join(format!("{entry}.spl")))
            .build()
            .expect("native archive build with entry failed")
    }

    fn objects_dir(&self, tag: &str) -> PathBuf {
        self.cache_dir(tag).join(super::cache_scope_segment()).join("objects")
    }

    fn object_files(&self, tag: &str) -> HashSet<PathBuf> {
        fs::read_dir(self.objects_dir(tag))
            .unwrap()
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "o"))
            .collect()
    }

    /// Module prefix -> cached object bytes, for every object in the scope dir.
    /// A module that was recompiled has two objects (old and new key); callers
    /// only read modules they expect to be unique.
    fn objects_by_module(&self, tag: &str) -> BTreeMap<String, Vec<Vec<u8>>> {
        let mut out: BTreeMap<String, Vec<Vec<u8>>> = BTreeMap::new();
        for path in self.object_files(tag) {
            let bytes = fs::read(&path).unwrap();
            let module = module_of_object(&bytes).unwrap_or_else(|| panic!("no module symbol in {}", path.display()));
            out.entry(module).or_default().push(bytes);
        }
        out
    }
}

/// Owner module of a cached object: the prefix before the first `__` of any
/// defined global symbol (`cons__consume` -> `cons`).
fn module_of_object(bytes: &[u8]) -> Option<String> {
    use object::{Object, ObjectSymbol};
    let file = object::File::parse(bytes).ok()?;
    file.symbols()
        .filter(|sym| sym.is_definition() && sym.is_global())
        .filter_map(|sym| sym.name().ok().map(str::to_string))
        .filter_map(|name| name.split_once("__").map(|(module, _)| module.to_string()))
        .next()
}

fn recompiled_modules(fixture: &Fixture, tag: &str, before: &HashSet<PathBuf>) -> BTreeSet<String> {
    fixture
        .object_files(tag)
        .difference(before)
        .map(|path| module_of_object(&fs::read(path).unwrap()).unwrap())
        .collect()
}

fn set(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|s| s.to_string()).collect()
}

fn unique_object(objects: &BTreeMap<String, Vec<Vec<u8>>>, module: &str) -> Vec<u8> {
    let entries = objects.get(module).unwrap_or_else(|| panic!("no cached object for module {module}"));
    assert_eq!(entries.len(), 1, "module {module} must have exactly one cached object, got {}", entries.len());
    entries[0].clone()
}

/// Link the archive against the real core-C runtime with a C runner that
/// prints `cons__consume()`, and return the runner's stdout.
#[cfg(target_os = "linux")]
pub(super) fn run_consume(fixture: &Fixture, tag: &str) -> String {
    use super::tools::{build_core_c_runtime_library, find_c_compiler};
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap()
        .to_path_buf();
    let runtime = build_core_c_runtime_library(&fixture.temp.path().join("rt")).expect("real core-C runtime");
    let runner = fixture.temp.path().join(format!("runner-{tag}.c"));
    fs::write(
        &runner,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t cons__consume(void);\nint main(void) { printf(\"consume=%lld\\n\", (long long)cons__consume()); return 0; }\n",
    )
    .unwrap();
    let executable = fixture.temp.path().join(format!("probe-{tag}"));
    let link = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root.join("src/runtime"))
        .arg(&runner)
        .arg(fixture.archive(tag))
        .arg(runtime)
        .args(["-Wl,--gc-sections", "-lpthread", "-ldl", "-lm", "-o"])
        .arg(&executable)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let output = std::process::Command::new(&executable).output().unwrap();
    assert!(output.status.success(), "runner failed: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

// ---------------------------------------------------------------------------
// Key-derivation units: tokenizer, key naming, span stripping, slice digest.
// ---------------------------------------------------------------------------

#[test]
fn source_tokens_are_identifier_runs_without_numeric_leaders() {
    let tokens = super::source_identifier_tokens("use prov.{make_pt, Pt}\nval p: Pt = make_pt()\nreturn p.y + 12 + 0x1f\n");
    for expected in ["use", "prov", "make_pt", "Pt", "val", "p", "y", "return"] {
        assert!(tokens.contains(expected), "missing token {expected}");
    }
    assert!(!tokens.contains("12") && !tokens.contains("0x1f"), "numeric literals are not identifiers");
}

#[test]
fn key_name_parts_drop_module_prefix_and_split_methods() {
    let parts = |key: &str| super::key_name_parts(key).into_iter().collect::<HashSet<String>>();
    let has = |key: &str, names: &[&str]| {
        let got = parts(key);
        for name in names {
            assert!(got.contains(*name), "{key}: missing {name} in {got:?}");
        }
        got
    };
    // Path words never become standalone parts: they only occur glued to
    // the rest of the key, which no source spells.
    let helper = has("app__mcp__main__helper", &["helper"]);
    for path_word in ["app", "mcp", "main"] {
        assert!(!helper.contains(path_word), "path word {path_word} leaked: {helper:?}");
    }
    has("lib__model__Point_dot_origin", &["Point", "origin"]);
    has("Point.origin", &["Point", "origin"]);
    has("provide", &["provide"]);
    has("rt_alloc", &["rt_alloc"]);
    // Names that themselves contain `__` or non-identifier characters: a
    // "tail after the last `__`" rule indexed these under nothing.
    has("prov__Foo_dot___init__", &["Foo", "__init__"]);
    has("prov____test__", &["__test__"]);
    has("prov__Stack_dot_empty?", &["Stack", "empty"]);
}

#[test]
fn quoted_payload_tokens_keep_names_and_drop_ast_words() {
    let payload = r#"([(Some(Generic { name: "List", args: [Simple("Pt")] }), Some(Identifier("LIMIT")))], Some(Simple("i64")), "a \"q\" b")"#;
    let tokens = super::quoted_payload_tokens(payload);
    for expected in ["List", "Pt", "LIMIT", "i64", "a", "q", "b"] {
        assert!(tokens.iter().any(|t| t == expected), "missing {expected} in {tokens:?}");
    }
    for ast_word in ["Some", "Generic", "name", "args", "Simple", "Identifier"] {
        assert!(!tokens.iter().any(|t| t == ast_word), "AST word {ast_word} leaked: {tokens:?}");
    }
}

#[test]
fn span_free_debug_strips_every_span_group() {
    let arg = simple_parser::ast::Argument {
        name: None,
        value: simple_parser::ast::Expr::Integer(1),
        span: simple_parser::Span::new(10, 20, 3, 4),
        label: None,
    };
    let shifted = simple_parser::ast::Argument {
        name: None,
        value: simple_parser::ast::Expr::Integer(1),
        span: simple_parser::Span::new(99, 120, 7, 1),
        label: None,
    };
    assert_ne!(format!("{arg:?}"), format!("{shifted:?}"), "fixture: raw Debug must carry the span");
    let stripped = super::span_free_debug(&arg);
    assert_eq!(stripped, super::span_free_debug(&shifted));
    assert!(!stripped.contains("Span {"), "{stripped}");
    assert!(stripped.contains("Integer(1)"), "{stripped}");
}

fn import_map_of(files: &[(&str, &str)]) -> super::imports::ImportMapResult {
    let root = PathBuf::from("/tmp/object-cache-slice-unit/src");
    let sources: Vec<(PathBuf, String)> = files
        .iter()
        .map(|(name, body)| (root.join(format!("{name}.spl")), body.to_string()))
        .collect();
    super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root)
}

#[test]
fn slice_digest_ignores_rows_the_module_never_names() {
    let base = import_map_of(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
    let widened = import_map_of(&[
        ("prov", PROV_BASE),
        ("cons", CONS),
        ("other", "fn other_value() -> i64:\n    return 6\n\nstruct Unrelated:\n    a: i64\n    b: i64\n"),
        ("newmod", "fn fresh_fn(k: i64) -> i64:\n    return k\n"),
    ]);
    let before = super::InterfaceSliceIndex::build(&base).digest_for_source(CONS);
    let after = super::InterfaceSliceIndex::build(&widened).digest_for_source(CONS);
    assert_eq!(before, after, "rows cons never names must not enter its slice");
    assert_eq!(before, super::InterfaceSliceIndex::build(&base).digest_for_source(CONS), "deterministic");
}

/// Every module's lowering registers the WHOLE project enum table
/// (`register_global_enums`), and codegen declares each enum as an import, so
/// an enum cons never names still reaches its object bytes (measured: an
/// `UND extra__Mode` symbol). The slice must therefore cover every enum.
#[test]
fn slice_digest_covers_every_enum_because_lowering_registers_them_all() {
    let base = import_map_of(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
    let with_enum = import_map_of(&[
        ("prov", PROV_BASE),
        ("cons", CONS),
        ("other", "fn other_value() -> i64:\n    return 5\n\nenum Gear:\n    Low\n    High\n"),
    ]);
    let with_variant = import_map_of(&[
        ("prov", PROV_BASE),
        ("cons", CONS),
        ("other", "fn other_value() -> i64:\n    return 5\n\nenum Gear:\n    Low\n    High\n    Top\n"),
    ]);
    let d = |r: &super::imports::ImportMapResult| super::InterfaceSliceIndex::build(r).digest_for_source(CONS);
    assert_ne!(d(&base), d(&with_enum), "adding an enum anywhere enters every slice");
    assert_ne!(d(&with_enum), d(&with_variant), "an enum's variant list enters every slice");
}

#[test]
fn slice_digest_tracks_named_struct_fields_signatures_and_field_name_collisions() {
    let base = import_map_of(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
    let before = super::InterfaceSliceIndex::build(&base).digest_for_source(CONS);
    let digest_with_prov = |prov: &str| {
        let result = import_map_of(&[("prov", prov), ("cons", CONS), ("other", OTHER)]);
        super::InterfaceSliceIndex::build(&result).digest_for_source(CONS)
    };
    assert_ne!(before, digest_with_prov(&PROV_BASE.replace("    y: i64\n", "    y: i64\n    z: i64\n")), "field add");
    assert_ne!(before, digest_with_prov(&PROV_BASE.replace("    x: i64\n    y: i64\n", "    y: i64\n    x: i64\n")), "field reorder");
    assert_ne!(before, digest_with_prov(&PROV_BASE.replace("    y: i64\n", "    y: f64\n")), "field type");
    assert_ne!(before, digest_with_prov(&PROV_BASE.replace("fn provide() -> i64", "fn provide(k: i64 = 0) -> i64")), "arity");
    assert_ne!(before, digest_with_prov(&PROV_BASE.replace("fn provide() -> i64", "fn provide() -> f64")), "return type");

    // A struct in an UNRELATED module that declares a field named like one cons
    // reads (`y`) changes the receiver-blind field resolution cons may use, so
    // it must enter cons's slice even though cons never names that struct.
    let colliding = import_map_of(&[
        ("prov", PROV_BASE),
        ("cons", CONS),
        ("other", "fn other_value() -> i64:\n    return 5\n\nstruct Shadow:\n    q: text\n    r: text\n    y: text\n"),
    ]);
    assert_ne!(before, super::InterfaceSliceIndex::build(&colliding).digest_for_source(CONS), "field-name collision");
}

#[test]
fn slice_digest_matches_field_names_only_through_member_access() {
    let shadow = "fn other_value() -> i64:\n    return 5\n\nstruct Shadow:\n    q: text\n    p: text\n";
    let base = import_map_of(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
    let with_shadow = import_map_of(&[("prov", PROV_BASE), ("cons", CONS), ("other", shadow)]);
    // CONS binds a local named `p` and reads `p.y`; it never reads `.p`.
    assert!(super::source_identifier_tokens(CONS).contains("p"));
    assert!(!super::source_member_tokens(CONS).contains("p"));
    assert_eq!(
        super::InterfaceSliceIndex::build(&base).digest_for_source(CONS),
        super::InterfaceSliceIndex::build(&with_shadow).digest_for_source(CONS),
        "a local sharing a foreign field's name is not a dependency on that struct"
    );
    let cons_reads_p = "use prov.{make_pt, Pt}\n\nfn consume(o) -> i64:\n    return o.p\n";
    assert_ne!(
        super::InterfaceSliceIndex::build(&base).digest_for_source(cons_reads_p),
        super::InterfaceSliceIndex::build(&with_shadow).digest_for_source(cons_reads_p),
        "a `.p` access is receiver-blind-resolvable against Shadow, so Shadow is a dependency"
    );
}

#[test]
fn slice_digest_follows_struct_field_types_transitively() {
    // cons names Outer only; Inner is reached through Outer's field type.
    let prov = "struct Inner:\n    v: i64\n\nstruct Outer:\n    inner: Inner\n\nfn make_outer() -> Outer:\n    return Outer(Inner(1))\n";
    let cons = "use prov.{make_outer, Outer}\n\nfn consume() -> Outer:\n    return make_outer()\n";
    let before = super::InterfaceSliceIndex::build(&import_map_of(&[("prov", prov), ("cons", cons)])).digest_for_source(cons);
    let inner_changed = prov.replace("struct Inner:\n    v: i64\n", "struct Inner:\n    w: i64\n    v: i64\n");
    let after = super::InterfaceSliceIndex::build(&import_map_of(&[("prov", &inner_changed), ("cons", cons)])).digest_for_source(cons);
    assert_ne!(before, after, "a layout change in a transitively reached struct must enter the slice");
}

#[test]
fn slice_digest_tracks_readonly_param_summary_flips() {
    let prov_ro = "pub struct B:\n    stmts: [i64]\n    id: i64\n\npub fn stmt_count(b: B) -> i64:\n    return b.stmts.len()\n";
    let prov_mut = "pub struct B:\n    stmts: [i64]\n    id: i64\n\npub fn stmt_count(b: B) -> i64:\n    b.id = 1\n    return b.stmts.len()\n";
    let cons = "use prov.{B, stmt_count}\n\nfn consume(b: B) -> i64:\n    return stmt_count(b)\n";
    let unrelated = "fn unrelated_fn() -> i64:\n    return 42\n";

    let ro_map = import_map_of(&[("prov", prov_ro), ("cons", cons), ("unrelated", unrelated)]);
    let mut_map = import_map_of(&[("prov", prov_mut), ("cons", cons), ("unrelated", unrelated)]);

    assert_eq!(
        ro_map.readonly_params.values().find(|v| !v.is_empty()),
        Some(&vec![true]),
        "prov_ro stmt_count must be proven readonly"
    );
    assert!(
        !mut_map.readonly_params.keys().any(|k| k.ends_with("stmt_count")),
        "prov_mut stmt_count must fail closed"
    );

    let ro_idx = super::InterfaceSliceIndex::build(&ro_map);
    let mut_idx = super::InterfaceSliceIndex::build(&mut_map);
    assert_ne!(
        ro_idx.digest_for_source(cons),
        mut_idx.digest_for_source(cons),
        "flipping an imported callee from read-only to mutating must invalidate callers"
    );
    assert_eq!(
        ro_idx.digest_for_source(unrelated),
        mut_idx.digest_for_source(unrelated),
        "unrelated modules must not be invalidated"
    );
}

#[test]
fn slice_digest_ignores_body_edits_that_only_shift_declaration_spans() {
    // A method with a defaulted parameter whose default is a call expression
    // (carries Argument spans). Inserting lines above it shifts every span.
    let prov = "class Cfg:\n    n: i64\n    fn probe(self, k: i64 = Cfg.seed(1)) -> i64:\n        return k\n    static fn seed(v: i64) -> i64:\n        return v\n";
    let cons = "use prov.{Cfg}\n\nfn consume(c: Cfg) -> i64:\n    return c.probe()\n";
    let before = super::InterfaceSliceIndex::build(&import_map_of(&[("prov", prov), ("cons", cons)])).digest_for_source(cons);
    let shifted = format!("fn padding_above() -> i64:\n    return 0\n\n\n{prov}");
    let after = super::InterfaceSliceIndex::build(&import_map_of(&[("prov", &shifted), ("cons", cons)])).digest_for_source(cons);
    assert_eq!(before, after, "span-only movement is not an interface change");
}

/// Direction 1: a body-only change in `prov` recompiles ONLY `prov`; the
/// relinked archive carries the new behaviour.
#[cfg(target_os = "linux")]
#[test]
fn body_only_change_recompiles_only_that_module_and_relinks_correctly() {
    let _guard = crate::pipeline::execution::runtime_bundle_env_lock_for_tests()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let fixture = Fixture::new(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
    let cold = fixture.build("t1");
    assert_eq!((cold.compiled, cold.cached), (3, 0), "cold build compiles every module");
    assert_eq!(run_consume(&fixture, "t1"), "consume=13");

    let before = fixture.object_files("t1");
    fixture.write("prov", &PROV_BASE.replace("return 11", "return 12"));
    let warm = fixture.build("t1");
    assert_eq!(
        recompiled_modules(&fixture, "t1", &before),
        set(&["prov"]),
        "a body-only change must recompile only the changed module"
    );
    assert_eq!((warm.compiled, warm.cached), (1, 2));
    assert_eq!(run_consume(&fixture, "t1"), "consume=14", "relinked archive must carry the new body");
}

/// Direction 2: an interface change in `prov` recompiles `prov` AND its
/// dependent `cons`, while the unrelated `other` stays cached.
#[cfg(target_os = "linux")]
#[test]
fn interface_change_recompiles_dependents_and_keeps_unrelated_cached() {
    let variants: [(&str, &str); 5] = [
        (
            "field add",
            "struct Pt:\n    x: i64\n    y: i64\n    z: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2, 3)\n\nfn provide() -> i64:\n    return 11\n",
        ),
        (
            "field reorder",
            "struct Pt:\n    y: i64\n    x: i64\n\nfn make_pt() -> Pt:\n    return Pt(2, 1)\n\nfn provide() -> i64:\n    return 11\n",
        ),
        (
            "field type change",
            "struct Pt:\n    x: i64\n    y: f64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2.0)\n\nfn provide() -> i64:\n    return 11\n",
        ),
        (
            "function arity change (defaulted param, caller text unchanged)",
            "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\nfn provide(k: i64 = 0) -> i64:\n    return 11 + k\n",
        ),
        (
            "function return type change",
            "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\nfn provide() -> f64:\n    return 11.0\n",
        ),
    ];
    for (label, prov_changed) in variants {
        let fixture = Fixture::new(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
        let cold = fixture.build("t2");
        assert_eq!((cold.compiled, cold.cached), (3, 0), "{label}: cold build");
        let before = fixture.object_files("t2");
        fixture.write("prov", prov_changed);
        let warm = fixture.build("t2");
        assert_eq!(
            recompiled_modules(&fixture, "t2", &before),
            set(&["cons", "prov"]),
            "{label}: the dependent must be rebuilt and the unrelated module reused"
        );
        assert_eq!((warm.compiled, warm.cached), (2, 1), "{label}: counts");
    }
}

/// Direction 3: dropping an import (and the module it pulled into the closure)
/// recompiles only the importing module.
#[cfg(target_os = "linux")]
#[test]
fn changed_import_set_recompiles_only_the_importing_module() {
    let fixture = Fixture::new(&[
        ("prov", PROV_BASE),
        ("cons", CONS),
        ("other", OTHER),
        ("helper", "fn helper_value() -> i64:\n    return 3\n"),
        ("cons2", "use helper.{helper_value}\n\nfn consume2() -> i64:\n    return helper_value()\n"),
    ]);
    let cold = fixture.build("t3");
    assert_eq!((cold.compiled, cold.cached), (5, 0));
    let before = fixture.object_files("t3");
    fixture.write("cons2", "fn consume2() -> i64:\n    return 3\n");
    fixture.remove("helper");
    let warm = fixture.build("t3");
    assert_eq!(
        recompiled_modules(&fixture, "t3", &before),
        set(&["cons2"]),
        "shrinking the import set must not touch modules that never named the dropped symbols"
    );
    assert_eq!((warm.compiled, warm.cached), (1, 3));
}

/// Oracle: every object the cache REUSES is byte-identical to the object a
/// cold build of the same world produces. This is the contract the key must
/// honour, independent of how the key is derived. Also pins the prerequisite
/// that a module's object is deterministic across builds.
#[cfg(target_os = "linux")]
#[test]
fn reused_objects_are_byte_identical_to_a_cold_build_of_the_same_world() {
    // World 2 changes only what cons and other cannot observe; world 2b
    // changes `prov.provide2`'s PARAMETER type, which the caller does observe
    // (it converts the argument at the call site). The oracle proves both
    // rather than assuming either.
    let prov_w1 = "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\nfn provide() -> i64:\n    return 11\n\nfn provide2(k: i64) -> i64:\n    return 1\n";
    let cons_w = "use prov.{make_pt, provide, provide2, Pt}\n\nfn consume() -> i64:\n    val p: Pt = make_pt()\n    return provide() + p.y + provide2(1)\n";
    let fixture = Fixture::new(&[("prov", prov_w1), ("cons", cons_w), ("other", OTHER)]);

    // World 1 twice, in separate caches: determinism prerequisite.
    fixture.build("w1a");
    fixture.build("w1b");
    let w1a = fixture.objects_by_module("w1a");
    let w1b = fixture.objects_by_module("w1b");
    for module in ["prov", "cons", "other"] {
        assert_eq!(
            unique_object(&w1a, module),
            unique_object(&w1b, module),
            "{module}: object bytes must be deterministic across builds of the same world"
        );
    }

    // World 2: prov body change plus a brand-new module with its own struct
    // and functions. Neither cons nor other can observe any of it. (A new
    // ENUM is observable everywhere -- world 3.)
    let prov_w2 = "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\nfn provide() -> i64:\n    return 12\n\nfn provide2(k: i64) -> i64:\n    return 1\n";
    let extra = "struct Extra:\n    p: i64\n    q: text\n\nfn extra_value(e: Extra) -> i64:\n    return e.p\n";
    fixture.write("prov", prov_w2);
    fixture.write("extra", extra);
    let before = fixture.object_files("w1a");
    let warm = fixture.build("w1a");
    assert_eq!(
        recompiled_modules(&fixture, "w1a", &before),
        set(&["extra", "prov"]),
        "only the changed and the new module may be compiled"
    );
    assert_eq!((warm.compiled, warm.cached), (2, 2));

    // Cold build of world 2 in a fresh cache is the oracle for the reused objects.
    fixture.build("w2");
    let reused = fixture.objects_by_module("w1a");
    let fresh = fixture.objects_by_module("w2");
    for module in ["cons", "other"] {
        assert_eq!(
            unique_object(&reused, module),
            unique_object(&fresh, module),
            "{module}: the reused object must equal the object a cold build of this world produces"
        );
    }

    // World 2b: only `provide2`'s PARAMETER type changes. The caller's text is
    // unchanged, but its object is not: the call site converts the `i64`
    // argument to the declared `f64` (Fable #15607 review: reusing the old
    // object printed 0 where a cold build prints the right value). So cons
    // must rebuild, and every object must equal a cold build of world 2b.
    fixture.write("prov", &prov_w2.replace("fn provide2(k: i64)", "fn provide2(k: f64)"));
    let before2b = fixture.object_files("w1a");
    let warm2b = fixture.build("w1a");
    assert_eq!(
        recompiled_modules(&fixture, "w1a", &before2b),
        set(&["cons", "prov"]),
        "a parameter-type change rebuilds the callee and its caller only"
    );
    assert_eq!((warm2b.compiled, warm2b.cached), (2, 2));
    let mut rebuilt2b: BTreeMap<String, Vec<Vec<u8>>> = BTreeMap::new();
    for path in fixture.object_files("w1a").difference(&before2b) {
        let bytes = fs::read(path).unwrap();
        rebuilt2b.entry(module_of_object(&bytes).unwrap()).or_default().push(bytes);
    }
    fixture.build("w2b");
    let fresh2b = fixture.objects_by_module("w2b");
    assert_eq!(unique_object(&rebuilt2b, "cons"), unique_object(&fresh2b, "cons"), "cons: rebuilt object must equal a cold build of world 2b");
    let reused2b = fixture.objects_by_module("w1a");
    for module in ["other", "extra"] {
        assert_eq!(
            unique_object(&reused2b, module),
            unique_object(&fresh2b, module),
            "{module}: the reused object must equal the object a cold build of world 2b produces"
        );
    }

    // World 3: an enum appears in the new module. `register_global_enums`
    // puts it into every module's lowering, so every module must rebuild,
    // and the result must still equal a cold build of world 3.
    fixture.write("extra", &format!("{extra}\nenum Mode:\n    Fast\n    Slow\n"));
    let before3 = fixture.object_files("w1a");
    let warm3 = fixture.build("w1a");
    assert_eq!((warm3.compiled, warm3.cached), (4, 0), "an enum add is observed by every module");
    let mut rebuilt3: BTreeMap<String, Vec<Vec<u8>>> = BTreeMap::new();
    for path in fixture.object_files("w1a").difference(&before3) {
        let bytes = fs::read(path).unwrap();
        rebuilt3.entry(module_of_object(&bytes).unwrap()).or_default().push(bytes);
    }
    fixture.build("w3");
    let fresh3 = fixture.objects_by_module("w3");
    for module in ["prov", "cons", "other", "extra"] {
        assert_eq!(
            unique_object(&rebuilt3, module),
            unique_object(&fresh3, module),
            "{module}: world-3 object must equal a cold build of world 3"
        );
    }
}


// ---------------------------------------------------------------------------
// Opus review (Fable unavailable) FIX items: rows reached by FUZZY lookups,
// dependency injection and HIR-inlined defaults must enter the slice.
// ---------------------------------------------------------------------------

fn digest_of(files: &[(&str, &str)], module_source: &str) -> u64 {
    super::InterfaceSliceIndex::build(&import_map_of(files)).digest_for_source(module_source)
}

/// `resolve_by_suffix` cuts an unresolved `foo_bar` at `_` and binds a unique
/// `bar`; adding `bar` anywhere must therefore reach the caller's slice.
#[test]
fn slice_digest_tracks_rows_reached_by_suffix_fallback() {
    let caller = "fn use_it() -> i64:\n    return helper_bar()\n";
    let without = digest_of(&[("caller", caller), ("other", OTHER)], caller);
    let with_bar = digest_of(&[("caller", caller), ("other", OTHER), ("lib", "fn bar() -> i64:\n    return 1\n")], caller);
    assert_ne!(without, with_bar, "a new `bar` can rebind `helper_bar`");
}

/// `resolve_name_variants` maps `point_norm` to `Point.norm` (and back).
#[test]
fn slice_digest_tracks_joined_type_method_spellings() {
    let caller = "fn use_it(p: i64) -> i64:\n    return point_norm(p)\n";
    let base = "struct Point:\n    x: i64\n\nimpl Point:\n    fn norm(self) -> i64:\n        return 1\n";
    let changed = base.replace("fn norm(self) -> i64", "fn norm(self) -> f64");
    assert_ne!(
        digest_of(&[("caller", caller), ("geo", base)], caller),
        digest_of(&[("caller", caller), ("geo", &changed)], caller),
        "`point_norm` reaches `Point.norm`"
    );
}

/// A trait row pulls in every implementer's rows: DI emits `{Impl}.new` for
/// implementers the injecting module never names.
#[test]
fn slice_digest_follows_trait_implementers() {
    let caller = "fn use_it(s: Store) -> i64:\n    return 1\n";
    let base = "trait Store:\n    fn get(self) -> i64\n\nstruct MemStore:\n    v: i64\n\nimpl Store for MemStore:\n    fn get(self) -> i64:\n        return self.v\n\nimpl MemStore:\n    static fn new() -> MemStore:\n        return MemStore(v: 0)\n";
    let changed = base.replace("static fn new() -> MemStore", "static fn new(k: i64 = 0) -> MemStore");
    assert_ne!(
        digest_of(&[("caller", caller), ("store", base)], caller),
        digest_of(&[("caller", caller), ("store", &changed)], caller),
        "an implementer's constructor change reaches modules that name the trait"
    );
}

/// The HIR import loader inlines a free function's default at each call site,
/// so a default-VALUE-only change is an interface change for callers.
#[test]
fn slice_digest_tracks_free_function_default_values() {
    let caller = "use prov.{provide}\n\nfn use_it() -> i64:\n    return provide()\n";
    let base = "fn provide(k: i64 = 0) -> i64:\n    return k\n";
    let changed = base.replace("= 0", "= 1");
    assert_ne!(
        digest_of(&[("caller", caller), ("prov", base)], caller),
        digest_of(&[("caller", caller), ("prov", &changed)], caller),
        "default-only change must enter the caller's slice"
    );
}

/// A free-function default naming a literal `val`/`const` is inlined at the
/// call site (`const_literal_census`), so editing only that literal is an
/// interface change for callers -- whether the callee declares the global or
/// imports it (seed_typed_val_default_not_callsite_constant_2026-12-09).
#[test]
fn slice_digest_tracks_literal_global_default_values() {
    let caller = "use prov.{provide}\n\nfn use_it() -> i64:\n    return provide(1) as i64\n";
    for decl in ["val B: u64 = 268435456\n", "const B: u64 = 268435456\n", "val B = 7\n", "const B = 7\n"] {
        let base = format!("{decl}\nfn provide(a: i64, k: u64 = B) -> u64:\n    return k\n");
        let changed = base.replace("268435456", "1024").replace("= 7", "= 8");
        assert_ne!(
            digest_of(&[("caller", caller), ("prov", &base)], caller),
            digest_of(&[("caller", caller), ("prov", &changed)], caller),
            "{decl}: literal-only change must enter the caller's slice"
        );
    }
    let prov = "use defs.{B}\n\nfn provide(a: i64, k: u64 = B) -> u64:\n    return k\n";
    let defs = "val B: u64 = 268435456\n";
    assert_ne!(
        digest_of(&[("caller", caller), ("prov", prov), ("defs", defs)], caller),
        digest_of(&[("caller", caller), ("prov", prov), ("defs", &defs.replace("268435456", "1024"))], caller),
        "imported literal-only change must enter the caller's slice"
    );
}


/// Named arguments and pattern fields name a field without a `.`.
#[test]
fn label_tokens_count_as_member_tokens() {
    let tokens = super::ModuleTokens::of_source("val q = Pt(x: 1, y: 2)\nval m = f(a::b)\nval p: Pt = q\n");
    assert!(tokens.members.contains("x") && tokens.members.contains("y"));
    assert!(!tokens.members.contains("a"), "`::` is a path, not a label");
    assert!(!tokens.members.contains("p"), "a top-level `val p: T` binds a local, not a field");
}

/// End to end: a default-value-only change rebuilds the caller and the
/// relinked binary carries the NEW default.
#[cfg(target_os = "linux")]
#[test]
fn default_value_change_recompiles_the_caller_and_relinks_correctly() {
    let prov = PROV_BASE.replace("fn provide() -> i64:\n    return 11\n", "fn provide(k: i64 = 11) -> i64:\n    return k\n");
    let fixture = Fixture::new(&[("prov", prov.as_str()), ("cons", CONS), ("other", OTHER)]);
    fixture.build("d1");
    assert_eq!(run_consume(&fixture, "d1"), "consume=13");
    fixture.write("prov", &prov.replace("= 11", "= 12"));
    let before = fixture.object_files("d1");
    fixture.build("d1");
    assert_eq!(recompiled_modules(&fixture, "d1", &before), set(&["cons", "prov"]));
    assert_eq!(run_consume(&fixture, "d1"), "consume=14", "caller must see the new default");
}

/// End to end: editing only the literal of a `val` that a free-function
/// default names rebuilds the caller, and the relinked binary carries the NEW
/// value (a warm cache used to keep the old inlined literal).
#[cfg(target_os = "linux")]
#[test]
fn literal_val_default_change_recompiles_the_caller_and_relinks_correctly() {
    let prov = PROV_BASE.replace(
        "fn provide() -> i64:\n    return 11\n",
        "val B = 11\n\nfn provide(k: i64 = B) -> i64:\n    return k\n",
    );
    let fixture = Fixture::new(&[("prov", prov.as_str()), ("cons", CONS), ("other", OTHER)]);
    fixture.build("v1");
    assert_eq!(run_consume(&fixture, "v1"), "consume=13");
    fixture.write("prov", &prov.replace("val B = 11", "val B = 12"));
    let before = fixture.object_files("v1");
    fixture.build("v1");
    assert_eq!(recompiled_modules(&fixture, "v1", &before), set(&["cons", "prov"]));
    assert_eq!(run_consume(&fixture, "v1"), "consume=14", "caller must see the new literal");
}

// ---------------------------------------------------------------------------
// Fable #15607 review: declaration headers and aliased re-exports.
// The HIR import loader reads every imported declaration HEADER (parameter
// types, method signatures, field defaults, global types, enum discriminants,
// type aliases), and the caller's codegen depends on what it reads: an
// `i64` argument passed to an `f64` parameter is converted at the call site.
// ---------------------------------------------------------------------------

/// Every `(prov, from, to, caller)` edit below changes only a declaration
/// HEADER the caller's object depends on, so the caller's slice must move.
#[test]
fn slice_digest_tracks_declaration_headers() {
    let pt = "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\n";
    let cons_pt = |expr: &str| format!("use prov.{{make_pt, Pt}}\n\nfn consume() -> i64:\n    val p: Pt = make_pt()\n    return {expr}\n");
    let free_param = (
        "fn provide2(k: i64) -> i64:\n    return k * 2\n".to_string(),
        "k: i64)",
        "k: f64)",
        "use prov.{provide2}\n\nfn consume() -> i64:\n    return provide2(3)\n".to_string(),
    );
    let cases: Vec<(&str, (String, &str, &str, String))> = vec![
        ("free fn parameter type", free_param),
        (
            "type alias named in a signature",
            (
                "type Num = i64\n\nfn provide2(k: Num) -> i64:\n    return (k as i64) * 2\n".to_string(),
                "type Num = i64",
                "type Num = f64",
                "use prov.{provide2}\n\nfn consume() -> i64:\n    return provide2(3)\n".to_string(),
            ),
        ),
        (
            "impl method parameter type",
            (format!("{pt}impl Pt:\n    fn scale(self, k: i64) -> i64:\n        return k * 2\n"), "k: i64)", "k: f64)", cons_pt("p.scale(3)")),
        ),
        (
            "static method parameter type",
            (format!("{pt}impl Pt:\n    static fn mk(k: i64) -> i64:\n        return k * 2\n"), "k: i64)", "k: f64)", cons_pt("Pt.mk(3)")),
        ),
        (
            "class method parameter type",
            (
                "class Box2:\n    v: i64\n    fn scale(self, k: i64) -> i64:\n        return k * 2\n".to_string(),
                "k: i64)",
                "k: f64)",
                "use prov.{Box2}\n\nfn consume(b: Box2) -> i64:\n    return b.scale(3)\n".to_string(),
            ),
        ),
        (
            "enum method return type",
            (
                "enum Mode:\n    A\n    B\n    fn code(self) -> i64:\n        return 7\n".to_string(),
                "-> i64",
                "-> f64",
                "use prov.{Mode}\n\nfn consume(m: Mode) -> i64:\n    return m.code() as i64\n".to_string(),
            ),
        ),
        (
            "struct field default",
            (
                "struct Pt:\n    x: i64\n    y: i64 = 5\n".to_string(),
                "= 5",
                "= 6",
                "use prov.{Pt}\n\nfn consume() -> i64:\n    val p = Pt(x: 1)\n    return p.y\n".to_string(),
            ),
        ),
        (
            "static global declared type",
            ("static B: i64 = 11\n".to_string(), "B: i64 = 11", "B: f64 = 12.0", "use prov.{B}\n\nfn consume() -> i64:\n    return B as i64\n".to_string()),
        ),
        (
            "enum explicit discriminant",
            (
                "enum Mode:\n    A = 1\n    B = 2\n".to_string(),
                "B = 2",
                "B = 7",
                "use prov.{Mode}\n\nfn consume(m: Mode) -> bool:\n    return m == Mode.B\n".to_string(),
            ),
        ),
        (
            "extern fn parameter type",
            (
                "extern fn rt_probe_value(k: i64) -> i64\n".to_string(),
                "k: i64",
                "k: f64",
                "use prov.{rt_probe_value}\n\nfn consume() -> i64:\n    return rt_probe_value(3)\n".to_string(),
            ),
        ),
        (
            "unit scalar base type",
            (
                "unit Id: i64\n\nfn provide2(k: Id) -> i64:\n    return 1\n".to_string(),
                "unit Id: i64",
                "unit Id: f64",
                "use prov.{provide2}\n\nfn consume() -> i64:\n    return provide2(3)\n".to_string(),
            ),
        ),
    ];
    for (what, (prov, from, to, caller)) in cases {
        let changed = prov.replace(from, to);
        assert_ne!(prov, changed, "{what}: fixture edit must apply");
        assert_ne!(
            digest_of(&[("caller", &caller), ("prov", &prov)], &caller),
            digest_of(&[("caller", &caller), ("prov", &changed)], &caller),
            "{what}: a header-only change must enter the caller's slice"
        );
    }
}

/// Negative cases: a body edit, a header edit of a declaration the caller
/// never names, a doc-comment edit, and a span shift leave the slice alone.
#[test]
fn slice_digest_ignores_bodies_docs_and_unnamed_headers() {
    let caller = "use prov.{provide2}\n\nfn consume() -> i64:\n    return provide2(3)\n";
    let prov = "fn provide2(k: i64) -> i64:\n    return k * 2\n\nfn unrelated(k: i64) -> i64:\n    return k\n\nstruct Far:\n    a: i64 = 1\n";
    let base = digest_of(&[("caller", caller), ("prov", prov)], caller);
    for (what, edited) in [
        ("callee body", prov.replace("return k * 2", "return k * 3")),
        ("unnamed fn header", prov.replace("fn unrelated(k: i64)", "fn unrelated(k: f64)")),
        ("unnamed struct field default", prov.replace("a: i64 = 1", "a: i64 = 2")),
        ("doc comment", prov.replace("fn provide2(k: i64) -> i64:\n", "fn provide2(k: i64) -> i64:\n    \"\"\"Doubles k.\"\"\"\n")),
        ("span shift", format!("fn padding_above() -> i64:\n    return 0\n\n\n{prov}")),
    ] {
        assert_eq!(base, digest_of(&[("caller", caller), ("prov", &edited)], caller), "{what}: must not enter the caller's slice");
    }
}

/// `use prov.{provide as pv}` + `export pv`: a caller that spells only `pv`
/// must reach `prov.provide`'s rows, directly and through two alias hops.
#[test]
fn slice_digest_follows_aliased_reexports_to_the_target() {
    let caller = "use facade.{pv}\n\nfn consume() -> i64:\n    return pv() as i64\n";
    let facade = "use prov.{provide as pv}\nexport pv\n\nfn fdummy() -> i64:\n    return 0\n";
    let prov = "fn provide(k: i64 = 11) -> i64:\n    return k\n\nfn unrelated(k: i64) -> i64:\n    return k\n";
    let d = |p: &str| digest_of(&[("caller", caller), ("facade", facade), ("prov", p)], caller);
    assert_ne!(d(prov), d(&prov.replace("= 11", "= 12")), "aliased default edit");
    assert_ne!(d(prov), d(&prov.replace("fn provide(k: i64", "fn provide(k: f64")), "aliased parameter type edit");
    assert_eq!(d(prov), d(&prov.replace("fn unrelated(k: i64)", "fn unrelated(k: f64)")), "an edit to a non-re-exported fn");

    let mid = "use prov.{provide as pa}\nexport pa\n\nfn mdummy() -> i64:\n    return 0\n";
    let facade2 = "use mid.{pa as pv}\nexport pv\n\nfn fdummy() -> i64:\n    return 0\n";
    let d2 = |p: &str| digest_of(&[("caller", caller), ("facade", facade2), ("mid", mid), ("prov", p)], caller);
    assert_ne!(d2(prov), d2(&prov.replace("= 11", "= 12")), "two-hop aliased default edit");
}

/// A TYPE re-exported under an alias (`use prov.{Pt as P}` + `export P`): a
/// field-default edit on `Pt` must reach a caller that spells only `P`.
#[test]
fn slice_digest_follows_aliased_type_reexports_to_the_target() {
    let caller = "use facade.{P}\n\nfn consume() -> i64:\n    val p = P(x: 1)\n    return p.y\n";
    let facade = "use prov.{Pt as P}\nexport P\n\nfn fdummy() -> i64:\n    return 0\n";
    let prov = "struct Pt:\n    x: i64\n    y: i64 = 5\n";
    let d = |p: &str| digest_of(&[("caller", caller), ("facade", facade), ("prov", p)], caller);
    assert_ne!(d(prov), d(&prov.replace("= 5", "= 6")), "aliased type field-default edit");
    assert_ne!(d(prov), d(&prov.replace("    y: i64 = 5\n", "    y: i64 = 5\n    z: i64\n")), "aliased type layout edit");
}

#[cfg(target_os = "linux")]
pub(super) fn assert_warm_rebuild_matches_cold(
    files: &[(&str, &str)],
    edit_file: &str,
    from: &str,
    to: &str,
    expect_recompiled: &[&str],
    expect_before: &str,
    expect_after: &str,
) {
    let fixture = Fixture::new(files);
    fixture.build("h1");
    assert_eq!(run_consume(&fixture, "h1"), expect_before, "cold build of the first world");
    let body = files.iter().find(|(n, _)| *n == edit_file).unwrap().1;
    assert!(body.contains(from), "fixture edit must apply");
    fixture.write(edit_file, &body.replace(from, to));
    let before = fixture.object_files("h1");
    fixture.build("h1");
    assert_eq!(recompiled_modules(&fixture, "h1", &before), set(expect_recompiled), "recompiled set after the edit");
    fixture.build("h2");
    assert_eq!(run_consume(&fixture, "h2"), expect_after, "cold build of the edited world");
    assert_eq!(run_consume(&fixture, "h1"), expect_after, "warm rebuild must print the cold-build value");
}

#[cfg(target_os = "linux")]
#[test]
fn free_fn_parameter_type_change_recompiles_the_caller() {
    let prov = "fn provide2(k: i64) -> i64:\n    return k * 2\n\nfn unrelated(k: i64) -> i64:\n    return k\n";
    let cons = "use prov.{provide2}\n\nfn consume() -> i64:\n    return provide2(3)\n";
    // Negative first: a header edit of a fn the caller never names.
    assert_warm_rebuild_matches_cold(
        &[("prov", prov), ("cons", cons), ("other", OTHER)],
        "prov",
        "fn unrelated(k: i64) -> i64:\n    return k",
        "fn unrelated(k: f64) -> i64:\n    return k as i64",
        &["prov"],
        "consume=6",
        "consume=6",
    );
    assert_warm_rebuild_matches_cold(
        &[("prov", prov), ("cons", cons), ("other", OTHER)],
        "prov",
        "k: i64) -> i64:\n    return k * 2",
        "k: f64) -> i64:\n    return (k * 2.0) as i64",
        &["cons", "prov"],
        "consume=6",
        "consume=6",
    );
}

#[cfg(target_os = "linux")]
#[test]
fn method_parameter_type_change_recompiles_the_caller() {
    let prov = "struct Pt:\n    x: i64\n    y: i64\n\nfn make_pt() -> Pt:\n    return Pt(1, 2)\n\nimpl Pt:\n    fn scale(self, k: i64) -> i64:\n        return k * 2\n";
    let cons = "use prov.{make_pt, Pt}\n\nfn consume() -> i64:\n    val p: Pt = make_pt()\n    return p.scale(3)\n";
    assert_warm_rebuild_matches_cold(
        &[("prov", prov), ("cons", cons), ("other", OTHER)],
        "prov",
        "k: i64) -> i64:\n        return k * 2",
        "k: f64) -> i64:\n        return (k * 2.0) as i64",
        &["cons", "prov"],
        "consume=6",
        "consume=6",
    );
}

/// Enum names are universal slice seeds (`register_global_enums` registers
/// every enum into every module), and a method row is keyed under its owner,
/// so an enum METHOD header edit conservatively rebuilds every module.
#[cfg(target_os = "linux")]
#[test]
fn enum_method_return_type_change_recompiles_the_caller() {
    let prov = "enum Mode:\n    A\n    B\n    fn code(self) -> i64:\n        return 7\n\nfn pick() -> Mode:\n    return Mode.B\n";
    let cons = "use prov.{Mode, pick}\n\nfn consume() -> i64:\n    val m = pick()\n    return m.code() as i64\n";
    assert_warm_rebuild_matches_cold(
        &[("prov", prov), ("cons", cons), ("other", OTHER)],
        "prov",
        "fn code(self) -> i64:\n        return 7",
        "fn code(self) -> f64:\n        return 7.5",
        &["cons", "other", "prov"],
        "consume=7",
        "consume=7",
    );
}

#[cfg(target_os = "linux")]
#[test]
fn struct_field_default_change_recompiles_the_constructing_caller() {
    let prov = "struct Pt:\n    x: i64\n    y: i64 = 5\n";
    let cons = "use prov.{Pt}\n\nfn consume() -> i64:\n    val p = Pt(x: 1)\n    return p.y\n";
    assert_warm_rebuild_matches_cold(&[("prov", prov), ("cons", cons), ("other", OTHER)], "prov", "= 5", "= 6", &["cons", "prov"], "consume=5", "consume=6");
}

#[cfg(target_os = "linux")]
#[test]
fn static_global_type_change_recompiles_the_reader() {
    let prov = "static B: i64 = 11\n";
    let cons = "use prov.{B}\n\nfn consume() -> i64:\n    return B as i64\n";
    assert_warm_rebuild_matches_cold(
        &[("prov", prov), ("cons", cons), ("other", OTHER)],
        "prov",
        "static B: i64 = 11",
        "static B: f64 = 12.0",
        &["cons", "prov"],
        "consume=11",
        "consume=12",
    );
}

#[cfg(target_os = "linux")]
#[test]
fn aliased_reexport_edit_recompiles_the_caller() {
    let prov = "fn provide(k: i64 = 11) -> i64:\n    return k\n";
    let facade = "use prov.{provide as pv}\nexport pv\n\nfn fdummy() -> i64:\n    return 0\n";
    let cons = "use facade.{pv}\n\nfn consume() -> i64:\n    return pv() as i64\n";
    let files = [("prov", prov), ("facade", facade), ("cons", cons), ("other", OTHER)];
    assert_warm_rebuild_matches_cold(&files, "prov", "= 11", "= 12", &["cons", "facade", "prov"], "consume=11", "consume=12");

    let prov2 = "fn provide2(k: i64) -> i64:\n    return k * 2\n";
    let facade2 = "use prov.{provide2 as pv}\nexport pv\n\nfn fdummy() -> i64:\n    return 0\n";
    let cons2 = "use facade.{pv}\n\nfn consume() -> i64:\n    return pv(3)\n";
    let files2 = [("prov", prov2), ("facade", facade2), ("cons", cons2), ("other", OTHER)];
    assert_warm_rebuild_matches_cold(
        &files2,
        "prov",
        "k: i64) -> i64:\n    return k * 2",
        "k: f64) -> i64:\n    return (k * 2.0) as i64",
        &["cons", "facade", "prov"],
        "consume=6",
        "consume=6",
    );

    let mid = "use prov.{provide as pa}\nexport pa\n\nfn mdummy() -> i64:\n    return 0\n";
    let facade3 = "use mid.{pa as pv}\nexport pv\n\nfn fdummy() -> i64:\n    return 0\n";
    let files3 = [("prov", prov), ("mid", mid), ("facade", facade3), ("cons", cons), ("other", OTHER)];
    assert_warm_rebuild_matches_cold(&files3, "prov", "= 11", "= 12", &["cons", "facade", "mid", "prov"], "consume=11", "consume=12");
}


/// Perf budget (seed_global_interface_cache_rebuild_latency_2026-10-05): a
/// no-edit rebuild must reuse every module, and a leaf body edit must
/// recompile at most that one module. The cache key is per-module
/// (`InterfaceSliceIndex`), never whole-project, so build cost after an edit
/// must not scale with module count. Budgets are generous wall-time bounds on a
/// 3-module archive: they trip only if the warm builds degrade toward a cold one.
#[test]
fn leaf_edit_recompile_count_and_time_budget() {
    let _guard = crate::pipeline::execution::runtime_bundle_env_lock_for_tests()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let fixture = Fixture::new(&[("prov", PROV_BASE), ("cons", CONS), ("other", OTHER)]);
    let t = std::time::Instant::now();
    let cold = fixture.build("b1");
    let cold_s = t.elapsed().as_secs_f64();
    assert_eq!((cold.compiled, cold.cached), (3, 0));

    let t = std::time::Instant::now();
    let same = fixture.build("b1");
    let same_s = t.elapsed().as_secs_f64();
    assert_eq!((same.compiled, same.cached), (0, 3), "no-edit rebuild must be all cache hits");

    fixture.write("other", &OTHER.replace("return 5", "return 6"));
    let t = std::time::Instant::now();
    let edit = fixture.build("b1");
    let edit_s = t.elapsed().as_secs_f64();
    assert!(edit.compiled <= 1, "leaf edit recompiled {} modules (budget 1)", edit.compiled);
    eprintln!("[iface-cache-budget] cold={cold_s:.2}s nochange={same_s:.2}s leaf_edit={edit_s:.2}s");
    assert!(same_s <= 30.0, "no-edit rebuild took {same_s:.1}s (budget 30s)");
    assert!(edit_s <= 30.0, "leaf-edit rebuild took {edit_s:.1}s (budget 30s)");
}

#[test]
fn precomputed_universal_slice_handles_member_only_and_ascii_tokens() {
    use super::{
        fuzzy_norm, source_dotted_pair_tokens, source_label_tokens, InterfaceSliceIndex, ModuleTokens,
    };
    let mut r1 = super::imports::ImportMapResult::default();
    r1.enum_defs.insert(
        "Color".to_string(),
        vec![("Red".to_string(), None), ("Custom".to_string(), Some(vec![simple_parser::Type::Simple("Payload".to_string())]))],
    );
    r1.struct_defs.insert(
        "m__Payload".to_string(),
        vec![("weight".to_string(), simple_parser::Type::Simple("i64".to_string()))],
    );
    r1.struct_defs.insert(
        "m__Other".to_string(),
        vec![("Color".to_string(), simple_parser::Type::Simple("i64".to_string()))],
    );
    let idx1 = InterfaceSliceIndex::build(&r1);

    let mut r2 = super::imports::ImportMapResult::default();
    r2.enum_defs = r1.enum_defs.clone();
    r2.struct_defs.insert(
        "m__Payload".to_string(),
        vec![("weight".to_string(), simple_parser::Type::Simple("f64".to_string()))],
    );
    r2.struct_defs.insert(
        "m__Other".to_string(),
        vec![("Color".to_string(), simple_parser::Type::Simple("i64".to_string()))],
    );
    let idx2 = InterfaceSliceIndex::build(&r2);

    // Module mentioning neither Color nor Payload still tracks Payload through
    // the universal Color enum payload closure.
    let unrelated = "fn main() -> i64:\n    0\n";
    assert_ne!(idx1.digest_for_source(unrelated), idx2.digest_for_source(unrelated));

    // Accessing `.Color` as a member token reaches the member-only struct row.
    let mut r3 = super::imports::ImportMapResult::default();
    r3.enum_defs = r1.enum_defs.clone();
    r3.struct_defs.insert(
        "m__Payload".to_string(),
        vec![("weight".to_string(), simple_parser::Type::Simple("i64".to_string()))],
    );
    r3.struct_defs.insert(
        "m__Other".to_string(),
        vec![("Color".to_string(), simple_parser::Type::Simple("f64".to_string()))],
    );
    let idx3 = InterfaceSliceIndex::build(&r3);
    assert_eq!(idx1.digest_for_source(unrelated), idx3.digest_for_source(unrelated));
    assert_ne!(
        idx1.digest_for_tokens(&ModuleTokens::of_source("fn f(x): x.Color\n")),
        idx3.digest_for_tokens(&ModuleTokens::of_source("fn f(x): x.Color\n"))
    );

    // ASCII fast-path token helpers match expected label and dotted pair forms.
    assert!(source_label_tokens("Pt(x: 1, y: 2)").contains("x"));
    let pairs = source_dotted_pair_tokens("Type.method()");
    assert!(pairs.contains("type_method"));
    assert!(pairs.contains(&fuzzy_norm("Typemethod")));
}

/// `native_cache_misses_identical_second_build_2026-09-13`: the entry module
/// was never cached, so an identical rebuild of a program whose closure is
/// only its entry recompiled everything (`compiled=1 reused=0` twice). The
/// entry's `main` -> `spl_main` rename is keyed by `is_entry`, so the entry is
/// cached like any other module, rebuilt when an interface it names changes,
/// and never served to a build where the same file is not the entry.
#[test]
fn identical_rebuild_reuses_the_entry_module_and_keys_it_by_role_and_interface() {
    let _guard = crate::pipeline::execution::runtime_bundle_env_lock_for_tests()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    const MAIN: &str = "use prov.{provide}\n\nfn main() -> i64:\n    return provide()\n";
    let fixture = Fixture::new(&[("prov", PROV_BASE), ("main", MAIN)]);
    let cold = fixture.build_with_entry("e1", "main");
    assert_eq!((cold.compiled, cold.cached), (2, 0), "cold build compiles every module");

    let same = fixture.build_with_entry("e1", "main");
    assert_eq!(
        (same.compiled, same.cached),
        (0, 2),
        "an identical rebuild must serve the entry module from the cache too"
    );

    let before = fixture.object_files("e1");
    let as_library = fixture.build("e1");
    assert_eq!(
        (as_library.compiled, as_library.cached),
        (1, 1),
        "the entry object must not be reused when the same file is not the entry"
    );
    assert_eq!(fixture.object_files("e1").difference(&before).count(), 1);

    let before = fixture.object_files("e1");
    fixture.write(
        "prov",
        &PROV_BASE.replace("fn provide() -> i64:\n    return 11\n", "fn provide(k: i64 = 11) -> i64:\n    return k\n"),
    );
    let changed = fixture.build_with_entry("e1", "main");
    assert_eq!(
        (changed.compiled, changed.cached),
        (2, 0),
        "an interface change the entry names must rebuild the cached entry object"
    );
    assert_eq!(fixture.object_files("e1").difference(&before).count(), 2);
}

/// Fable #15607 review, item 3: `y: i64 = B` built as `Pt(x: 1)` in ANOTHER
/// module printed 1 for `B = 11` on a cold build. The importing module
/// lowered the default `B` in its own scope, where `B` is an untyped global,
/// so the stored word went through a tagged-value decode (8 -> 1, 11 -> 1,
/// 16 -> 2; 12, 13, 100 survived). A default naming a literal `val`/`const`
/// of the declaring file now takes that literal, exactly as an imported free
/// function's default does, and a literal edit rebuilds the constructor.
#[cfg(target_os = "linux")]
#[test]
fn imported_struct_field_default_naming_a_literal_global_takes_its_value() {
    let cons = "use prov.{Pt}\n\nfn consume() -> i64:\n    val p = Pt(x: 1)\n    return p.y\n";
    for (decl, from, to) in [("val B = 11\n", "val B = 11", "val B = 16"), ("const B: i64 = 8\n", "= 8", "= 16")] {
        let prov = format!("{decl}\nstruct Pt:\n    x: i64\n    y: i64 = B\n");
        let before = if decl.contains("11") { "consume=11" } else { "consume=8" };
        assert_warm_rebuild_matches_cold(&[("prov", prov.as_str()), ("cons", cons), ("other", OTHER)], "prov", from, to, &["cons", "prov"], before, "consume=16");
    }
    let class_prov = "val B = 11\n\nclass Pt:\n    x: i64\n    y: i64 = B\n";
    assert_warm_rebuild_matches_cold(&[("prov", class_prov), ("cons", cons), ("other", OTHER)], "prov", "val B = 11", "val B = 16", &["cons", "prov"], "consume=11", "consume=16");
}
