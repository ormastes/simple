//! A name that is only read may read a struct where it lies, but only while
//! nothing can write that struct. Code that runs without a call in the text
//! counts too: `xs.map(bump)`, `k == j` with an own `__eq__`, `print` of a struct.
//! Bug: doc/08_tracking/bug/db/seed_struct_read_in_place_across_hidden_call_2026-12-31.sdn

mod common;

use common::lower_to_mir;
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_parser::Parser;
use std::path::PathBuf;
use std::process::Command;

const DEFS: &str = r#"
struct S:
    n: i64
    name: text

enum Kind:
    A
    B

class Hold:
    kind: Kind
    o: S?
    s: S
    xs: [S]

var gh = Hold(kind: Kind.A, o: None, s: S(n: 1, name: "g"), xs: [])
var hits = 0

fn mk(n: i64) -> S:
    S(n: n, name: "s{n}")

fn hit():
    hits = hits + 1
    gh.o!.n = 100
    gh.s.n = 100
    gh.xs[0].n = 100

fn reset():
    hits = 0
    gh.o = Some(mk(3))
    gh.s = mk(3)
    gh.xs = [mk(3)]

struct K:
    k: i64

impl K:
    fn to_text() -> text:
        hit()
        "K"

    fn __eq__(o: K) -> bool:
        hit()
        true

    fn len() -> i64:
        hit()
        1

    fn dbl() -> i64:
        hit()
        2

fn inc(x: i64) -> i64:
    x + 1

fn twice(x: i64) -> i64:
    var y = inc(x)
    y = inc(y)
    y

fn in_block(x: i64) -> i64:
    val y = if x > 0:
        bump(x)
    else:
        0
    y

fn via_known(x: i64) -> i64:
    inc(bump(x))

fn by_equality(x: i64) -> i64:
    if K(k: x) == K(k: 1): 1 else: 0

fn bump(x: i64) -> i64:
    hit()
    x

fn bumpb(x: i64) -> bool:
    hit()
    true

fn add2(a: i64, b: i64) -> i64:
    hit()
    a + b
"#;

const PARAMS: &str = "o: S?, h: Hold, xs: [i64], ks: [K], k: K, x: i64?, f: fn(i64) -> i64";
const ARGS: &str = "gh.o, gh, [1, 2], [K(k: 1)], K(k: 1), Some(1), bump";

/// Each reads the struct as `m` (or `o`) after the statement `@`.
const SHAPES: &[(&str, &str)] = &[
    ("if_val", "    if val m = o:\n        @\n        t = m.n\n"),
    ("is_some", "    if o.is_some():\n        @\n        t = o.n\n"),
    ("case_some", "    match o:\n        case Some(m):\n            @\n            t = m.n\n        case None: t = 9\n"),
    ("field", "    val m = h.s\n    @\n    t = m.n\n"),
    ("element", "    val m = h.xs[0]\n    @\n    t = m.n\n"),
    ("for_each", "    for m in h.xs:\n        @\n        t = t + m.n\n"),
];

/// Statements that run `hit` without a call of it, or of an own function, in
/// the text, and two that call it plainly.
const HIDDEN: &[(&str, &str)] = &[
    ("map_named", "val y = xs.map(bump)"),
    ("map_via_known", "val y = xs.map(via_known)"),
    ("map_in_block", "val y = xs.map(in_block)"),
    ("map_by_equality", "val y = xs.map(by_equality)"),
    ("map_lambda_known", "val y = xs.map(\\q: inc(bump(q)))"),
    ("map_param", "val y = xs.map(f)"),
    ("map_lambda", "val y = xs.map(\\q: bump(q))"),
    ("map_local", "val g = bump; val y = xs.map(g)"),
    ("map_from_list", "val g = [bump]; val y = xs.map(g[0])"),
    ("map_from_tuple", "val g = (bump, 1); val y = xs.map(g.0)"),
    ("filter", "val y = xs.filter(bumpb)"),
    ("any", "val y = xs.any(bumpb)"),
    ("fold", "val y = xs.fold(0, add2)"),
    ("option_map", "val y = x.map(bump)"),
    ("eq", "val y = k == K(k: 1)"),
    ("ne", "val y = k != K(k: 1)"),
    ("list_eq_option", "val y = (Some(k) == Some(K(k: 1))) == true"),
    ("option_eq", "val y = Some(k) == Some(k)"),
    ("getter", "val y = k.dbl"),
    ("own_len", "val y = k.len()"),
    ("to_text", "val y = k.to_text()"),
    ("call_param", "val y = f(1)"),
    ("call", "hit()"),
];

/// Statements that run no code of the program: the read stays in place.
const PLAIN: &[(&str, &str)] = &[
    ("arith", "val y = xs[0] + xs.len()"),
    ("text", "val y = \"{xs[0]} a\".len()"),
    ("tuple", "val y = (1, \"a\") == (1, \"b\")"),
    ("structs", "val y = ks.len()"),
    ("map_known", "val y = xs.map(inc)"),
    ("map_known_calls", "val y = xs.map(twice)"),
    ("struct_equality", "val y = h.s == h.s"),
    ("struct_lookup", "val y = h.xs.contains(h.s)"),
    ("enum_equality", "val y = Kind.A == h.kind"),
];

fn cases<'a>(stmts: &'a [(&'a str, &'a str)]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (shape, body) in SHAPES {
        for (name, stmt) in stmts {
            let line = body.lines().find(|l| l.trim() == "@").expect("hole");
            let indent = &line[..line.len() - 1];
            let stmt = stmt.replace("; ", &format!("\n{indent}"));
            let name = format!("{shape}_{name}");
            let text = format!(
                "\nfn {name}({PARAMS}) -> i64:\n    var t = 0\n{}    t\n\nfn run_{name}() -> i64:\n    reset()\n    val r = {name}({ARGS})\n    r * 10 + (if hits > 0: 1 else: 0)\n",
                body.replace('@', &stmt)
            );
            out.push((name, text));
        }
    }
    out
}

fn source(cases: &[(String, String)]) -> String {
    format!("{DEFS}{}", cases.iter().map(|(_, text)| text.as_str()).collect::<String>())
}

fn mir(source: &str) -> simple_compiler::mir::MirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = simple_compiler::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lower_to_mir(&lowerer.lower_module(&ast).expect("HIR"), None).expect("MIR")
}

/// Every case reads 3, and the statement did run `hit`.
fn wrong(run: &dyn Fn(&str) -> i64) -> Vec<(String, i64)> {
    cases(HIDDEN)
        .into_iter()
        .map(|(name, _)| {
            let got = run(&name);
            (name, got)
        })
        .filter(|(_, got)| *got != 31)
        .collect()
}

#[test]
fn values_interpreter() {
    let source = source(&cases(HIDDEN));
    let bad = wrong(&|name| {
        interpreter::clear_module_cache();
        interpreter::clear_interpreter_state();
        let ast = Parser::new(&format!("{source}\nmain = run_{name}()\n"))
            .parse()
            .expect("parse");
        interpreter::evaluate_module(&ast.items).expect("interpret") as i64
    });
    assert!(bad.is_empty(), "(case, got), want 31: {bad:?}");
}

#[test]
fn values_jit() {
    let bad = wrong(&|name| {
        let case: Vec<_> = cases(HIDDEN).into_iter().filter(|(n, _)| n == name).collect();
        let m = mir(&format!("{}\nfn main() -> i64:\n    run_{name}()\n", source(&case)));
        let mut jit = JitCompiler::new_static().expect("Cranelift");
        jit.compile_module(&m).expect("compile");
        unsafe {
            jit.call_i64_void("__module_init").ok();
            jit.call_i64_void("main").expect("run")
        }
    });
    assert!(bad.is_empty(), "(case, got), want 31: {bad:?}");
}

#[test]
fn values_native() {
    let all = cases(HIDDEN);
    let calls: String = all
        .iter()
        .map(|(name, _)| format!("    print \"{name} {{run_{name}()}}\"\n"))
        .collect();
    let want: String = all.iter().map(|(name, _)| format!("{name} 31\n")).collect();
    let temp = tempfile::tempdir().expect("tempdir");
    let src = temp.path().join("src");
    std::fs::create_dir_all(&src).expect("src");
    std::fs::write(src.join("main.spl"), format!("{}\nfn main():\n{calls}", source(&all))).expect("write");
    let bin = temp.path().join("probe");
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let result = NativeProjectBuilder::new(repo, bin.clone())
        .config(NativeBuildConfig {
            backend: "cranelift".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temp.path().join("cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(src.clone())
        .entry_file(src.join("main.spl"))
        .build()
        .expect("native build");
    assert_eq!(result.failed, 0, "{:?}", result.failures);
    let out = Command::new(&bin).output().expect("run");
    let got = String::from_utf8_lossy(&out.stdout).into_owned();
    let bad: Vec<_> = got.lines().zip(want.lines()).filter(|(got, want)| got != want).collect();
    assert!(
        bad.is_empty() && got.lines().count() == all.len(),
        "(got, want): {bad:?}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn a_statement_that_runs_no_code_keeps_the_read_in_place() {
    // `match` on a parameter has never been read in place.
    let mut all = cases(PLAIN);
    all.retain(|(name, _)| !name.starts_with("case_some"));
    let m = mir(&source(&all));
    let copied: Vec<_> = all
        .iter()
        .filter(|(name, _)| {
            let f = m.functions.iter().find(|f| f.name == *name).expect("fixture function");
            f.blocks
                .iter()
                .flat_map(|b| b.instructions.iter())
                .any(|i| matches!(i, MirInst::AggregateCopy { .. }))
        })
        .map(|(name, _)| name)
        .collect();
    assert!(copied.is_empty(), "copies the struct: {copied:?}");
    // A loop over a field walks the list itself, not a snapshot of it.
    let snapshots: Vec<_> = all
        .iter()
        .filter(|(name, _)| {
            let f = m.functions.iter().find(|f| f.name == *name).expect("fixture function");
            f.blocks.iter().flat_map(|b| b.instructions.iter()).any(|i| {
                matches!(i, MirInst::Call { target, .. } if *target == CallTarget::from_name("rt_array_copy"))
            })
        })
        .map(|(name, _)| name)
        .collect();
    assert!(snapshots.is_empty(), "copies the list: {snapshots:?}");
}
