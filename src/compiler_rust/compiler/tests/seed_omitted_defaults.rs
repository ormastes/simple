//! An omitted argument takes the default the interpreter gives it, in the JIT and
//! in a native build too. Where a compiled lane cannot know that default it refuses
//! the call; the slot is never left unset (it was padded with tagged nil and read
//! back as 3).

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter;
use simple_compiler::pipeline::{module_loader, NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, mir};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Mutex;
use tempfile::tempdir;

static TEST_LOCK: Mutex<()> = Mutex::new(());

type Files<'a> = &'a [(&'a str, &'a str)];

fn write_files(dir: &Path, files: Files) {
    for (name, content) in files {
        std::fs::write(dir.join(name), content).unwrap();
    }
}

fn load(main: &Path) -> simple_parser::ast::Module {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main.to_path_buf()));
    module_loader::load_module_with_imports(main, &mut HashSet::new()).unwrap()
}

fn interpret(files: Files) -> Result<i64, String> {
    let _serial = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let ast = load(&dir.path().join("main.spl"));
    let result = interpreter::evaluate_module(&ast.items).map_err(|e| e.to_string());
    interpreter::set_current_file(None);
    result.map(i64::from)
}

/// Compiled code only: this lane has no interpreter to fall back to.
fn jit(files: Files) -> Result<i64, String> {
    let _serial = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main = dir.path().join("main.spl");
    let ast = load(&main);
    let hint = simple_compiler::pipeline::native_single_file_project_hint(&main);
    let hir = hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
        &ast,
        &main,
        hint.as_deref(),
        HashMap::new(),
    );
    interpreter::set_current_file(None);
    let mir = mir::lower_to_mir(&hir.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("{e:?}"))?;
    jit.compile_module(&mir).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("{e:?}")) }
}

/// Standard output of a native build of `main.spl` (each file compiled on its own).
fn native(files: Files) -> Result<String, String> {
    let _serial = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempdir().unwrap();
    let source = dir.path().join("src");
    std::fs::create_dir_all(&source).unwrap();
    write_files(&source, files);
    let exe = dir.path().join("probe");
    let built = NativeProjectBuilder::new(dir.path().to_path_buf(), exe.clone())
        .config(NativeBuildConfig {
            entry_closure: true,
            cache_dir: Some(dir.path().join("cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .map_err(|e| format!("{e:?}"))?;
    if built.failed != 0 {
        return Err(format!("{} file(s) failed: {:?}", built.failed, built.failures));
    }
    let run = std::process::Command::new(exe).output().unwrap();
    assert!(run.status.success(), "{run:?}");
    Ok(String::from_utf8_lossy(&run.stdout).trim().to_string())
}

const TRAITS: &str = r#"
pub val CAP: i64 = 5
pub trait Plus:
    fn base() -> i64
    fn plus(m: i64 = 5) -> i64:
        self.base() * 100 + m
    fn capped(m: i64 = CAP) -> i64:
        self.base() * 100 + m
    fn minus(m: i64 = -4) -> i64:
        self.base() * 100 + m
    fn two(k: i64, m: i64 = 5, j: i64 = 6) -> i64:
        self.base() * 1000 + k * 100 + m * 10 + j
    fn mixed(s: text = "abc", f: f64 = 2.5, b: bool = true) -> i64:
        if b and f == 2.5 and s == "abc": 1 else: 0
    fn again() -> i64:
        self.plus() + 1
"#;

/// The four ways a type takes a trait's default methods.
const TYPES: &str = r#"
pub struct Impl:
    n: i64
impl Plus for Impl:
    fn base() -> i64:
        self.n
pub class ImplClass:
    n: i64
impl Plus for ImplClass:
    fn base() -> i64:
        self.n
pub struct Own:
    n: i64
impl Plus for Own:
    fn base() -> i64:
        self.n
    fn plus(m: i64 = 7) -> i64:
        self.n * 1000 + m
"#;

/// Call, value.
const CALLS: &[(&str, i64)] = &[
    ("Impl(n: 1).plus()", 105),
    ("Impl(n: 1).plus(2)", 102),
    ("Impl(n: 1).plus(m: 3)", 103),
    ("Impl(n: 1).capped()", 105),
    ("Impl(n: 1).minus()", 96),
    ("Impl(n: 1).two(2)", 1256),
    ("Impl(n: 1).two(2, 3)", 1236),
    ("Impl(n: 1).two(k: 2)", 1256),
    ("Impl(n: 1).two(2, j: 9)", 1259),
    ("Impl(n: 1).two(j: 9, k: 2)", 1259),
    ("Impl(n: 1).mixed()", 1),
    ("Impl(n: 1).again()", 106),
    ("ImplClass(n: 1).plus()", 105),
    ("ImplClass(n: 1).again()", 106),
    // An own method keeps its own default, also behind the trait's `again`.
    ("Own(n: 1).plus()", 1007),
    ("Own(n: 1).again()", 1008),
    ("Own(n: 1).two(2)", 1256),
];

fn one_file(decls: &str, call: &str) -> String {
    format!("{decls}\nfn main() -> i64:\n    {call}\n")
}

#[test]
fn inherited_trait_method_takes_its_default() {
    let decls = format!("{TRAITS}{TYPES}");
    let mut wrong = Vec::new();
    for (call, expected) in CALLS {
        let same = one_file(&decls, call);
        let lib_main = one_file("use quarry.{Impl, ImplClass, Own, Plus}\nval CAP: i64 = 99", call);
        let trait_main = one_file(&format!("use quarry.{{Plus}}\nval CAP: i64 = 99\n{TYPES}"), call);
        for (shape, files) in [
            ("one file", vec![("main.spl", same.as_str())]),
            ("type in a library", vec![("quarry.spl", decls.as_str()), ("main.spl", lib_main.as_str())]),
            ("impl in the entry", vec![("quarry.spl", TRAITS), ("main.spl", trait_main.as_str())]),
        ] {
            for (lane, got) in [("interpreter", interpret(&files)), ("jit", jit(&files))] {
                if got != Ok(*expected) {
                    wrong.push(format!("{lane}, {shape}: {call} = {got:?}, want {expected}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A native build compiles each file on its own.
#[test]
fn inherited_trait_method_takes_its_default_in_a_native_build() {
    let (names, values): (Vec<_>, Vec<_>) = CALLS.iter().copied().unzip();
    let body: String = names.iter().map(|call| format!("    print {call}\n")).collect();
    let expected = values.iter().map(i64::to_string).collect::<Vec<_>>().join("\n");
    let decls = format!("{TRAITS}{TYPES}");
    let same = format!("{decls}\nfn main():\n{body}");
    assert_eq!(native(&[("main.spl", &same)]).as_deref(), Ok(expected.as_str()), "one file");
    let lib_main = format!("use quarry.{{Impl, ImplClass, Own, Plus}}\nfn main():\n{body}");
    assert_eq!(
        native(&[("quarry.spl", &decls), ("main.spl", &lib_main)]).as_deref(),
        Ok(expected.as_str()),
        "type in a library"
    );
    let trait_main = format!("use quarry.{{Plus}}\nval CAP: i64 = 99\n{TYPES}\nfn main():\n{body}");
    assert_eq!(
        native(&[("quarry.spl", TRAITS), ("main.spl", &trait_main)]).as_deref(),
        Ok(expected.as_str()),
        "impl in the entry"
    );
}

/// `class T with Trait` (the interpreter has no inherited methods there).
#[test]
fn class_with_trait_takes_the_default() {
    let main = one_file(
        &format!("{TRAITS}\nclass C with Plus:\n    n: i64\n    fn base() -> i64:\n        self.n"),
        "C(n: 1).plus()",
    );
    assert_eq!(jit(&[("main.spl", &main)]), Ok(105));
}

/// Which default applies is known only when the receiver's type is: `Own` has 7, the
/// trait 5. Such a call is refused, and the driver interprets it.
#[test]
fn default_behind_a_trait_typed_receiver_is_never_guessed() {
    let decls = format!("{TRAITS}{TYPES}");
    let mut wrong = Vec::new();
    for show in ["fn show(p: Plus) -> i64:", "fn show<T: Plus>(p: T) -> i64:", "fn show(p) -> i64:"] {
        for call in ["p.plus()", "p.two(2)", "p.two(k: 2)", "p.two(2, j: 9)"] {
            for (arg, expected) in [("Impl(n: 1)", [105, 1256, 1256, 1259]), ("Own(n: 1)", [1007, 1256, 1256, 1259])] {
                let at = ["p.plus()", "p.two(2)", "p.two(k: 2)", "p.two(2, j: 9)"].iter().position(|c| *c == call).unwrap();
                let main = one_file(&format!("{decls}\n{show}\n    {call}"), &format!("show({arg})"));
                let files: Files = &[("main.spl", &main)];
                let what = format!("{show} {call} with {arg}");
                if interpret(files) != Ok(expected[at]) {
                    wrong.push(format!("interpreter: {what} = {:?}", interpret(files)));
                }
                let got = jit(files);
                if got.as_ref().is_ok_and(|v| *v != expected[at]) || got.as_ref().is_err_and(|e| !e.contains("omits")) {
                    wrong.push(format!("jit: {what} = {got:?}, want {} or a refusal", expected[at]));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let main = format!("{decls}\nfn show(p: Plus) -> i64:\n    p.plus()\nfn main():\n    print show(Own(n: 1))\n");
    let got = native(&[("main.spl", &main)]);
    assert!(got.as_ref().is_err_and(|e| e.contains("omits")), "native: {got:?}");
}

/// A trait-typed receiver with every argument given is not affected.
#[test]
fn full_call_behind_a_trait_bound_still_compiles() {
    let main = one_file(
        &format!("{TRAITS}{TYPES}\nfn show<T: Plus>(p: T) -> i64:\n    p.plus(2)"),
        "show(Impl(n: 1))",
    );
    assert_eq!(jit(&[("main.spl", &main)]), Ok(102));
}

/// The interpreter runs these initializers on `T(...)`. A compiled construction only
/// stored the arguments in the fields.
#[test]
fn construction_with_an_initializer_is_never_a_field_store() {
    let cases: &[(&str, &str, i64)] = &[
        ("fn __init__(n: i64 = 5):\n        self.n = n", "B().n", 5),
        ("fn __init__(k: i64, j: i64 = 5):\n        self.n = k * 10 + j", "B(4).n", 45),
        ("fn __init__(k: i64):\n        self.n = k + 1", "B(4).n", 5),
        ("fn __init__():\n        self.n = 7", "B().n", 7),
        ("fn new(k: i64):\n        self.n = k + 5", "B(1).n", 6),
    ];
    let mut wrong = Vec::new();
    for (method, call, expected) in cases {
        let class = format!("pub class B:\n    n: i64\n    {method}\n");
        let same = one_file(&class, call);
        let main = one_file("use quarry.{B}", call);
        for files in [vec![("main.spl", same.as_str())], vec![("quarry.spl", class.as_str()), ("main.spl", main.as_str())]] {
            if interpret(&files) != Ok(*expected) {
                wrong.push(format!("interpreter: {method}: {:?}", interpret(&files)));
            }
            let got = jit(&files);
            if !got.as_ref().is_err_and(|e| e.contains("initializer")) {
                wrong.push(format!("jit: {method}: {got:?}"));
            }
            let printed: Vec<(&str, String)> = files
                .iter()
                .map(|(name, text)| (*name, text.replace("fn main() -> i64:\n    ", "fn main():\n    print ")))
                .collect();
            let printed: Vec<(&str, &str)> = printed.iter().map(|(name, text)| (*name, text.as_str())).collect();
            let got = native(&printed);
            if !got.as_ref().is_err_and(|e| e.contains("initializer")) {
                wrong.push(format!("native: {method}: {got:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A plain class and a static factory are untouched.
#[test]
fn construction_without_an_initializer_still_compiles() {
    let class = "class B:\n    n: i64\n    m: i64 = 2\n    static fn new(k: i64 = 5) -> B:\n        B(n: k + 1)";
    assert_eq!(jit(&[("main.spl", &one_file(class, "B(n: 1).n * 100 + B.new().n * 10 + B.new(2).m"))]), Ok(162));
}
