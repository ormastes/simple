//! Shared `@when`/`@elif`/`@else`/`@end` conformance corpus, run through the
//! Rust seed. The SAME fixtures and expectations are run through the
//! pure-Simple preprocessor by
//! `test/01_unit/compiler/frontend/when_block_conformance_spec.spl`; the two
//! compilers must agree on every row.

use simple_parser::cond_compile::{default_target, select_branches};
use simple_parser::Parser;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Mutex;

const TARGET_OS: [&str; 6] = ["windows", "linux", "macos", "freebsd", "simpleos", "none"];
const TARGET_ARCH: [&str; 3] = ["x86_64", "aarch64", "riscv64"];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn corpus_dir() -> PathBuf {
    repo_root().join("test/fixtures/conditional_compile/conformance")
}

fn read_path(path: &PathBuf) -> String {
    std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
        .replace('\r', "")
}

fn read(name: &str) -> String {
    read_path(&corpus_dir().join(name))
}

/// Every `TAG_[A-Z0-9_]*` token in `text`.
fn tags(text: &str) -> BTreeSet<String> {
    let bytes = text.as_bytes();
    let mut out = BTreeSet::new();
    let mut i = 0;
    while i + 4 <= bytes.len() {
        if &bytes[i..i + 4] == b"TAG_" {
            let mut j = i + 4;
            while j < bytes.len() && (bytes[j].is_ascii_uppercase() || bytes[j].is_ascii_digit() || bytes[j] == b'_') {
                j += 1;
            }
            out.insert(text[i..j].to_string());
            i = j;
        } else {
            i += 1;
        }
    }
    out
}

/// Non-comment, non-empty, tab-split rows of a corpus table, each with
/// exactly `columns` cells (a malformed row is a corpus bug, not a skip).
fn table(name: &str, columns: usize) -> Vec<Vec<String>> {
    read(name)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let cols: Vec<String> = l.split('\t').map(|c| c.trim().to_string()).collect();
            assert_eq!(cols.len(), columns, "{name}: malformed row {l:?}");
            cols
        })
        .collect()
}

struct Row {
    fixture: String,
    os: String,
    arch: String,
    expected: BTreeSet<String>,
    error: bool,
}

fn rows() -> Vec<Row> {
    table("expectations.tsv", 5)
        .into_iter()
        .map(|c| Row {
            fixture: c[0].clone(),
            os: c[1].clone(),
            arch: c[2].clone(),
            expected: if c[3] == "-" { BTreeSet::new() } else { c[3].split(',').map(str::to_string).collect() },
            error: match c[4].as_str() {
                "-" => false,
                "error" => true,
                other => panic!("expectations.tsv: unknown diag class {other:?}"),
            },
        })
        .collect()
}

#[test]
fn corpus_selects_expected_branches_and_keeps_line_count() {
    let rows = rows();
    assert!(rows.len() >= 50, "corpus must not be vacuous: {} rows", rows.len());
    let mut failures = Vec::new();
    for row in &rows {
        let source = read(&row.fixture);
        let label = format!("{} {}/{}", row.fixture, row.os, row.arch);
        let all = tags(&source);
        for tag in &row.expected {
            if !all.contains(tag) {
                failures.push(format!("{label}: expected tag {tag} is not in the fixture"));
            }
        }
        let sel = select_branches(&source, &row.os, &row.arch);
        if sel.balanced == row.error || sel.diagnostics.is_empty() == row.error {
            failures.push(format!("{label}: expected error={} but diagnostics {:?}", row.error, sel.diagnostics));
        }
        if sel.source.split('\n').count() != source.split('\n').count() {
            failures.push(format!("{label}: line count changed"));
        }
        let mut got = tags(&sel.source);
        // The seed selects a function by a bare architecture name later, in
        // `pipeline::cfg_strip`. Here it must still have its condition.
        if row.fixture == "cfg.spl"
            && !row.expected.contains("TAG_BOTH")
            && sel.source.contains("@cfg(x86_64 or aarch64)\nfn third(")
            && !got.remove("TAG_BOTH")
        {
            failures.push(format!("{label}: a condition is left without its function"));
        }
        if got != row.expected {
            failures.push(format!("{label}: expected {:?}, got {:?}", row.expected, got));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn corpus_fixtures_parse_through_the_lexer_mask_for_every_row() {
    for row in rows() {
        let source = read(&row.fixture);
        let parsed = Parser::new_for_target(&source, &row.os, &row.arch).parse();
        if row.error {
            assert!(parsed.is_err(), "{}: must be a parse error", row.fixture);
            continue;
        }
        let module = parsed
            .unwrap_or_else(|e| panic!("{} {}/{}: {e:?}", row.fixture, row.os, row.arch));
        assert!(!module.items.is_empty() || row.expected.is_empty(), "{}: nothing parsed", row.fixture);
    }
}

/// Every structurally malformed fixture is rejected for every target: the
/// mask is unbalanced and the parser fails instead of compiling both branches.
#[test]
fn malformed_corpus_fails_closed_for_every_target() {
    let files: Vec<String> = read("malformed_files.txt")
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_string)
        .collect();
    assert_eq!(files.len(), 12, "malformed_files.txt must list every malformed fixture");
    for file in &files {
        let source = read(file);
        for os in TARGET_OS {
            for arch in TARGET_ARCH {
                let sel = select_branches(&source, os, arch);
                assert!(!sel.balanced, "{file} {os}/{arch}: must be unbalanced, got {:?}", sel.diagnostics);
                let error = Parser::new_for_target(&source, os, arch)
                    .parse()
                    .expect_err(&format!("{file} {os}/{arch}: must be a parse error"));
                assert!(error.to_string().contains("invalid conditional compilation"), "{file}: {error}");
            }
        }
    }
}

#[test]
fn unbalanced_directives_fail_closed_on_the_lexer_path() {
    for source in ["@when(os=\"windows\"):\nval a = 1\n", "@else:\nval a = 1\n", "@end\n", "@elif(linux):\nval a = 1\n"] {
        for os in TARGET_OS {
            let error = Parser::new_for_target(source, os, "x86_64")
                .parse()
                .expect_err("unbalanced block must be a parse error, never both branches");
            assert!(error.to_string().contains("invalid conditional compilation"), "{os}: {error}");
        }
    }
}

/// Every real @when-bearing source file selects one parseable branch for
/// every corpus target.
#[test]
fn owner_files_parse_for_every_corpus_target() {
    let files: Vec<String> = read("owner_files.txt")
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_string)
        .collect();
    assert_eq!(files.len(), 10, "owner_files.txt must list every @when owner");
    for file in &files {
        let source = read_path(&repo_root().join(file));
        assert!(source.contains("@when("), "{file}: no longer carries @when; update owner_files.txt");
        for os in TARGET_OS {
            for arch in TARGET_ARCH {
                let sel = select_branches(&source, os, arch);
                assert!(sel.balanced && sel.diagnostics.is_empty(), "{file} {os}/{arch}: {:?}", sel.diagnostics);
                assert_eq!(sel.source.split('\n').count(), source.split('\n').count(), "{file} {os}/{arch}");
                Parser::new_for_target(&source, os, arch)
                    .parse()
                    .unwrap_or_else(|e| panic!("{file} {os}/{arch}: {e:?}"));
            }
        }
    }
}

#[test]
fn actual_dynlib_owner_excludes_kernel_import_on_hosted_targets() {
    let source = read_path(&repo_root().join("src/os/posix/dynlib.spl"));
    assert!(source.contains("@when(baremetal or simpleos):"));
    let explicit_os_source = source.replace("@when(baremetal or simpleos):", "@when(os=\"none\" or os=\"simpleos\"):");
    for os in TARGET_OS {
        for arch in TARGET_ARCH {
            let selected = select_branches(&source, os, arch);
            let explicit_selected = select_branches(&explicit_os_source, os, arch);
            assert!(explicit_selected.balanced && explicit_selected.diagnostics.is_empty());
            assert_eq!(selected.source, explicit_selected.source, "alias/explicit OS mismatch: {os}/{arch}");
            assert!(selected.balanced && selected.diagnostics.is_empty(), "{os}/{arch}: {:?}", selected.diagnostics);
            let kernel = os == "simpleos" || os == "none";
            assert_eq!(selected.source.contains("use os.posix.dylib_async.{"), kernel, "{os}/{arch}");
            for declaration in ["fn dylib_open(path:", "fn dylib_symbol(handle:",
                "fn dylib_symbol_is_process_callable(handle:", "fn dylib_close(handle:"] {
                assert_eq!(selected.source.contains(declaration), !kernel, "{os}/{arch}: {declaration}");
            }
            assert!(selected.source.contains("use os.posix.host_dynlib_sffi.{"));
            assert_eq!(selected.source.split('\n').count(), source.split('\n').count());
            Parser::new_for_target(&source, os, arch).parse()
                .unwrap_or_else(|e| panic!("dynlib {os}/{arch}: {e:?}"));
        }
    }
}

/// Process environment is global: every test that mutates it holds this.
static ENV_LOCK: Mutex<()> = Mutex::new(());

struct EnvGuard(Vec<(&'static str, Option<String>)>);

impl EnvGuard {
    fn set(vars: [(&'static str, &str); 3]) -> Self {
        let saved = vars.iter().map(|(k, _)| (*k, std::env::var(k).ok())).collect();
        for (key, value) in vars {
            if value == "-" {
                std::env::remove_var(key);
            } else {
                std::env::set_var(key, value);
            }
        }
        Self(saved)
    }
}

impl Drop for EnvGuard {
    fn drop(&mut self) {
        for (key, value) in self.0.drain(..) {
            match value {
                Some(v) => std::env::set_var(key, v),
                None => std::env::remove_var(key),
            }
        }
    }
}

#[test]
fn env_driven_target_selection_matches_the_corpus() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let rows = table("env_targets.tsv", 5);
    assert!(rows.len() >= 9, "env corpus must not be vacuous");
    let os_else = read("os_else.spl");
    for row in rows {
        let _env = EnvGuard::set([
            ("SIMPLE_TARGET_OS", &row[0]),
            ("SIMPLE_TARGET_ARCH", &row[1]),
            ("SIMPLE_NATIVE_BUILD_TARGET", &row[2]),
        ]);
        let label = format!("os={} arch={} triple={}", row[0], row[1], row[2]);
        assert_eq!(default_target(), (row[3].as_str(), row[4].as_str()), "{label}");
        // Parser::new evaluates against default_target(): the surviving
        // branch of os_else.spl is decided by the environment alone.
        let module = Parser::new(&os_else).parse().unwrap_or_else(|e| panic!("{label}: {e:?}"));
        assert_eq!(module.items.len(), 2, "{label}: exactly label + main must survive");
        let (os, arch) = default_target();
        let expected = if row[3] == "windows" { "TAG_WINDOWS" } else { "TAG_OTHER" };
        assert_eq!(tags(&select_branches(&os_else, os, arch).source), BTreeSet::from([expected.to_string()]), "{label}");
    }
}

#[test]
fn cfg_arch_pass_rejects_empty_and_handles_non_top_level_and_eof() {
    for cond in ["", "not", "all", "any", "and", "or", "()"] {
        let src = format!("@cfg({cond})\nfn gone() -> i64: 1\n");
        let sel = select_branches(&src, "linux", "x86_64");
        assert!(!sel.balanced && !sel.diagnostics.is_empty(), "@cfg({cond}) must error: {sel:?}");
    }

    // extern fn and indented methods are evaluated directly (not left to cfg_strip).
    let ext = "@cfg(arm64)\nextern fn only_arm() -> i64\nfn kept() -> i64: 1\n";
    let sel_ext = select_branches(ext, "linux", "x86_64");
    assert!(sel_ext.balanced && sel_ext.diagnostics.is_empty(), "{sel_ext:?}");
    assert!(!sel_ext.source.contains("only_arm") && sel_ext.source.contains("kept"));

    let method = "class Box:\n    a: i64\n    @cfg(arm64)\n    fn only_arm() -> i64: 1\n    fn kept() -> i64: 2\n";
    let sel_method = select_branches(method, "linux", "x86_64");
    assert!(sel_method.balanced && sel_method.diagnostics.is_empty(), "{sel_method:?}");
    assert!(!sel_method.source.contains("only_arm") && sel_method.source.contains("kept"));

    // Blank line before any @cfg does not attach the earlier attribute to the false @cfg.
    let separated = "@inline\n\n@cfg(false)\nfn gone() -> i64: 1\nfn kept() -> i64: 2\n";
    let sel_sep = select_branches(separated, "linux", "x86_64");
    assert!(sel_sep.balanced && sel_sep.diagnostics.is_empty(), "{sel_sep:?}");
    assert!(sel_sep.source.contains("@inline") && !sel_sep.source.contains("gone") && sel_sep.source.contains("kept"));

    // Dangling @cfg(false) + attribute at EOF removes both lines.
    let eof = "fn kept() -> i64: 1\n@cfg(false)\n@export(\"x\")";
    let sel_eof = select_branches(eof, "linux", "x86_64");
    assert!(sel_eof.balanced && sel_eof.diagnostics.is_empty(), "{sel_eof:?}");
    assert!(sel_eof.source.contains("kept") && !sel_eof.source.contains("@export"));

    // Top-level bare `export foo` (without `from`) is evaluated directly.
    let bare_exp = "@cfg(arm64)\nexport only_arm\nfn kept() -> i64: 1\n";
    let sel_exp = select_branches(bare_exp, "linux", "x86_64");
    assert!(sel_exp.balanced && sel_exp.diagnostics.is_empty(), "{sel_exp:?}");
    assert!(!sel_exp.source.contains("only_arm") && sel_exp.source.contains("kept"));
}

/// Regression test for `seed_cfg_condition_without_architecture_ignored_2026-12-24`:
/// every non-architecture `@cfg` condition on `fn`, every `@cfg` (arch included)
/// on `struct`/`class`/`enum`, spaced single-quoted `@cfg(os = 'x')`, and unknown
/// words in `@cfg` and `@when` must be evaluated (or fail closed), never ignored.
#[test]
fn seed_cfg_nonarch_types_spacing_and_unknown_words() {
    use simple_parser::ast::Node;

    // 1. baremetal on functions
    let baremetal_src = "@cfg(baremetal)\nfn part() -> i64: 1\n@cfg(not(baremetal))\nfn part() -> i64: 2\n";
    let linux_bm = select_branches(baremetal_src, "linux", "aarch64");
    assert!(linux_bm.balanced && linux_bm.diagnostics.is_empty(), "{linux_bm:?}");
    assert!(linux_bm.source.contains("2") && !linux_bm.source.contains("1"));
    let parsed_linux_bm = Parser::new_for_target(baremetal_src, "linux", "aarch64").parse().unwrap();
    assert_eq!(parsed_linux_bm.items.len(), 1);
    let none_bm = select_branches(baremetal_src, "none", "riscv64");
    assert!(none_bm.balanced && none_bm.diagnostics.is_empty(), "{none_bm:?}");
    assert!(none_bm.source.contains("1") && !none_bm.source.contains("2"));
    let parsed_none_bm = Parser::new_for_target(baremetal_src, "none", "riscv64").parse().unwrap();
    assert_eq!(parsed_none_bm.items.len(), 1);

    // 2. linux on functions
    let linux_src = "@cfg(linux)\nfn part() -> i64: 10\n@cfg(not(linux))\nfn part() -> i64: 20\n";
    let on_linux = select_branches(linux_src, "linux", "aarch64");
    assert!(on_linux.balanced && on_linux.diagnostics.is_empty(), "{on_linux:?}");
    assert!(on_linux.source.contains("10") && !on_linux.source.contains("20"));
    let on_win = select_branches(linux_src, "windows", "x86_64");
    assert!(on_win.balanced && on_win.diagnostics.is_empty(), "{on_win:?}");
    assert!(on_win.source.contains("20") && !on_win.source.contains("10"));

    // 3. feature=x on functions (with SIMPLE_FEATURES unset and set)
    {
        let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let saved = std::env::var("SIMPLE_FEATURES").ok();
        let feature_src = "@cfg(feature=x)\nfn part() -> i64: 100\n@cfg(not(feature=x))\nfn part() -> i64: 200\n";

        std::env::remove_var("SIMPLE_FEATURES");
        let off = select_branches(feature_src, "linux", "x86_64");
        assert!(off.balanced && off.diagnostics.is_empty(), "{off:?}");
        assert!(off.source.contains("200") && !off.source.contains("100"));
        assert_eq!(Parser::new_for_target(feature_src, "linux", "x86_64").parse().unwrap().items.len(), 1);

        std::env::set_var("SIMPLE_FEATURES", "other, x");
        let on = select_branches(feature_src, "linux", "x86_64");
        assert!(on.balanced && on.diagnostics.is_empty(), "{on:?}");
        assert!(on.source.contains("100") && !on.source.contains("200"));
        assert_eq!(Parser::new_for_target(feature_src, "linux", "x86_64").parse().unwrap().items.len(), 1);

        match saved {
            Some(v) => std::env::set_var("SIMPLE_FEATURES", v),
            None => std::env::remove_var("SIMPLE_FEATURES"),
        }
    }

    // 4. unknown word in @cfg on a function fails closed
    for src in [
        "@cfg(no_such_word)\nfn part() -> i64: 1\n@cfg(not(no_such_word))\nfn part() -> i64: 2\n",
        "@cfg(not(no_such_word))\nfn part() -> i64: 1\n",
    ] {
        let sel = select_branches(src, "linux", "x86_64");
        assert!(!sel.balanced && sel.diagnostics.iter().any(|d| d.contains("no_such_word")), "{sel:?}");
        let err = Parser::new_for_target(src, "linux", "x86_64").parse().unwrap_err().to_string();
        assert!(err.contains("no_such_word"), "{err}");
    }

    // 5. @cfg on struct, class, and enum (architectures included)
    let enum_src = "\
@cfg(riscv64)
enum Kind:
    Riscv
@cfg(not(riscv64))
enum Kind:
    Other
";
    let enum_arm = Parser::new_for_target(enum_src, "linux", "aarch64").parse().unwrap();
    assert_eq!(enum_arm.items.len(), 1);
    match &enum_arm.items[0] {
        Node::Enum(e) => assert_eq!(e.variants.iter().map(|v| v.name.as_str()).collect::<Vec<_>>(), vec!["Other"]),
        other => panic!("expected enum, got {other:?}"),
    }
    let enum_rv = Parser::new_for_target(enum_src, "linux", "riscv64").parse().unwrap();
    assert_eq!(enum_rv.items.len(), 1);
    match &enum_rv.items[0] {
        Node::Enum(e) => assert_eq!(e.variants.iter().map(|v| v.name.as_str()).collect::<Vec<_>>(), vec!["Riscv"]),
        other => panic!("expected enum, got {other:?}"),
    }

    let struct_src = "\
@cfg(x86_64)
struct Shape:
    x: i64
@cfg(not(x86_64))
struct Shape:
    y: i64
";
    let struct_x86 = Parser::new_for_target(struct_src, "linux", "x86_64").parse().unwrap();
    assert_eq!(struct_x86.items.len(), 1);
    match &struct_x86.items[0] {
        Node::Struct(s) => assert_eq!(s.fields.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), vec!["x"]),
        other => panic!("expected struct, got {other:?}"),
    }
    let struct_arm = Parser::new_for_target(struct_src, "linux", "aarch64").parse().unwrap();
    assert_eq!(struct_arm.items.len(), 1);
    match &struct_arm.items[0] {
        Node::Struct(s) => assert_eq!(s.fields.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), vec!["y"]),
        other => panic!("expected struct, got {other:?}"),
    }

    let class_src = "\
@cfg(linux)
class Holder:
    linux_field: i64
@cfg(not(linux))
class Holder:
    other_field: i64
";
    let class_linux = Parser::new_for_target(class_src, "linux", "x86_64").parse().unwrap();
    assert_eq!(class_linux.items.len(), 1);
    match &class_linux.items[0] {
        Node::Class(c) => assert_eq!(c.fields.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), vec!["linux_field"]),
        other => panic!("expected class, got {other:?}"),
    }
    let class_win = Parser::new_for_target(class_src, "windows", "x86_64").parse().unwrap();
    assert_eq!(class_win.items.len(), 1);
    match &class_win.items[0] {
        Node::Class(c) => assert_eq!(c.fields.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), vec!["other_field"]),
        other => panic!("expected class, got {other:?}"),
    }

    // 6. spaces and single quotes in @cfg(os = 'x')
    let spaced_ok = "@cfg(os = 'linux')\nfn part() -> i64: 7\n@cfg(not(os = 'linux'))\nfn part() -> i64: 8\n";
    let spaced_linux = select_branches(spaced_ok, "linux", "x86_64");
    assert!(spaced_linux.balanced && spaced_linux.diagnostics.is_empty(), "{spaced_linux:?}");
    assert!(spaced_linux.source.contains("7") && !spaced_linux.source.contains("8"));
    let spaced_win = select_branches(spaced_ok, "windows", "x86_64");
    assert!(spaced_win.balanced && spaced_win.diagnostics.is_empty(), "{spaced_win:?}");
    assert!(spaced_win.source.contains("8") && !spaced_win.source.contains("7"));
    let spaced_unknown = "@cfg(os = 'x')\nfn part() -> i64: 9\n";
    let spaced_err = select_branches(spaced_unknown, "linux", "x86_64");
    assert!(!spaced_err.balanced && spaced_err.diagnostics.iter().any(|d| d.contains("unsupported cfg OS `x`")), "{spaced_err:?}");
    let spaced_parse_err = Parser::new_for_target(spaced_unknown, "linux", "x86_64").parse().unwrap_err().to_string();
    assert!(spaced_parse_err.contains("unsupported cfg OS `x`"), "{spaced_parse_err}");

    // 7. unknown word in @when fails closed (error, not warning + false)
    for src in [
        "@when(bogus_word):\nfn a() -> i64: 1\n@else:\nfn a() -> i64: 2\n@end\n",
        "@when(not(bogus_word)):\nfn a() -> i64: 1\n@end\n",
        "@when(true or bogus_word):\nfn a() -> i64: 1\n@end\n",
    ] {
        let sel = select_branches(src, "linux", "x86_64");
        assert!(!sel.balanced && sel.diagnostics.iter().any(|d| d.contains("bogus_word")), "{sel:?}");
        let err = Parser::new_for_target(src, "linux", "x86_64").parse().unwrap_err().to_string();
        assert!(err.contains("bogus_word"), "{err}");
    }
}
