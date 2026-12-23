//! `.unwrap()` and `.expect(..)` on a flat optional integer hand back the
//! number, not the tagged word: a `u64?` gave the address of its heap cell from
//! both, an `i64?` or `u32?` gave eight times the number from `.expect(..)`.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn some_u64(v: u64) -> u64?: Some(v)
fn some_i64(v: i64) -> i64?: Some(v)
fn some_u32(v: u32) -> u32?: Some(v)

struct Slot:
    n: u64?

fn unwrap_call() -> u64: some_u64(41u64).unwrap()
fn unwrap_local() -> u64:
    val o = some_u64(41u64)
    val u = o.unwrap()
    u + 1u64
fn unwrap_field() -> u64:
    val s = Slot(n: Some(41u64))
    s.n.unwrap()
fn unwrap_three() -> u64: some_u64(3u64).unwrap()
fn unwrap_zero() -> u64: some_u64(0u64).unwrap()
fn unwrap_max() -> u64: some_u64(18446744073709551615u64).unwrap()

fn compare_local() -> bool:
    val d = some_u64(1u64)
    d.unwrap() != 1u64

fn expect_u64() -> u64: some_u64(41u64).expect("present")
fn expect_max() -> u64: some_u64(18446744073709551615u64).expect("present")
fn expect_i64() -> i64: some_i64(41).expect("present")
fn expect_negative() -> i64: some_i64(-41).expect("present")
fn expect_three() -> i64: some_i64(3).expect("present")
fn expect_u32() -> u32: some_u32(41u32).expect("present")
fn expect_local() -> i64:
    val n = some_i64(41).expect("present")
    n + 1
"#;

#[test]
fn optional_integers_unwrap_and_expect_to_their_number() {
    let ast = Parser::new(SOURCE).parse().expect("fixture grammar");
    let hir = hir::lower(&ast).expect("fixture HIR");
    let mir = mir::lower_to_mir(&hir).expect("fixture MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir).expect("fixture compiles");
    let wanted: [(&str, u64); 14] = [
        ("unwrap_call", 41),
        ("unwrap_local", 42),
        ("unwrap_field", 41),
        ("unwrap_three", 3),
        ("unwrap_zero", 0),
        ("unwrap_max", u64::MAX),
        ("compare_local", 0),
        ("expect_u64", 41),
        ("expect_max", u64::MAX),
        ("expect_i64", 41),
        ("expect_negative", -41i64 as u64),
        ("expect_three", 3),
        ("expect_u32", 41),
        ("expect_local", 42),
    ];
    let wrong: Vec<String> = wanted
        .iter()
        .filter_map(|(name, want)| {
            // SAFETY: every fixture function takes nothing and returns an integer.
            let got = unsafe { jit.call_i64_void(name) }.expect(name) as u64;
            (got != *want).then(|| format!("{name}: {got}, wanted {want}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

const ABSENT: &str = r#"
fn no_u64() -> u64?: None
fn no_i64() -> i64?: None

fn unwrap_none_u64() -> u64: no_u64().unwrap()
fn expect_none_u64() -> u64: no_u64().expect("the reason")
fn expect_none_i64() -> i64: no_i64().expect("the reason")
"#;

/// Runs one fixture function when named in the environment; a stop ends the process.
#[test]
fn absent_child() {
    let Ok(name) = std::env::var("ABSENT_FIXTURE") else {
        return;
    };
    let ast = Parser::new(ABSENT).parse().expect("fixture grammar");
    let hir = hir::lower(&ast).expect("fixture HIR");
    let mir = mir::lower_to_mir(&hir).expect("fixture MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir).expect("fixture compiles");
    eprintln!("COMPILED");
    // SAFETY: every fixture function takes nothing and returns an integer.
    let got = unsafe { jit.call_i64_void(&name) }.expect("fixture function");
    eprintln!("WENT ON with {got}");
}

#[test]
fn an_absent_integer_stops_unwrap_and_expect() {
    let mut wrong = Vec::new();
    for name in ["unwrap_none_u64", "expect_none_u64", "expect_none_i64"] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "absent_child", "--nocapture"])
            .env("ABSENT_FIXTURE", name)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(err.contains("COMPILED"), "{name} did not compile: {err}");
        if out.status.success() || err.contains("WENT ON") {
            wrong.push(format!("{name}: {err}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
