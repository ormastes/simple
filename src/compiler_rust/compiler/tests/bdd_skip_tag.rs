//! Count a literal skip tag separately and prove other tagged bodies execute.
use simple_compiler::{codegen::JitCompiler, hir, interpreter, mir};
use simple_parser::{test_analyzer::extract_file_test_meta, Parser};

const EXAMPLES: &str = r#"
describe "tag behavior":
    it "skip me", tag: ["fast", "skip"]:
        expect(1).to_equal(2)
    it "run me", tag: ["skipper"]:
        expect(3).to_equal(4)
"#;

#[test]
fn discovery_counts_one_skip() {
    let ast = Parser::new(EXAMPLES).parse().unwrap();
    let meta = extract_file_test_meta(&ast.items, None);
    assert_eq!(meta.total_tests, 2);
    assert_eq!(meta.skipped_count, 1);
}

#[test]
fn interpreter_skips_only_the_exact_tag() {
    interpreter::clear_bdd_state();
    let ast = Parser::new(EXAMPLES).parse().unwrap();
    interpreter::evaluate_module(&ast.items).unwrap();
    let results = interpreter::get_test_results();
    assert_eq!(results.len(), 2);
    assert_eq!((&*results[0].1, results[0].3), ("skip me", true));
    assert_eq!((&*results[1].1, results[1].2, results[1].3), ("run me", false, false));
}

#[test]
fn jit_counts_skip_and_executes_other_tagged_body() {
    assert_eq!(run_jit(EXAMPLES), (vec![(1, 1)], 1));
}

fn run_jit(examples: &str) -> (Vec<(usize, usize)>, usize) {
    use simple_runtime::value::bdd_sffi::{rt_bdd_clear_state, rt_bdd_skipped_count, rt_bdd_snapshot_results};
    rt_bdd_clear_state();
    let mut source = String::from("pub fn main() -> i64:\n");
    for line in examples.lines() {
        source.push_str(&format!("    {line}\n"));
    }
    source.push_str("    return 0\n");
    let ast = Parser::new(&source).parse().unwrap();
    let hir = hir::lower(&ast).unwrap();
    let mir = mir::lower_to_mir(&hir).unwrap();
    let mut jit = JitCompiler::new_static().unwrap();
    jit.compile_module(&mir).unwrap();
    unsafe {
        jit.call_i64_void("main").unwrap();
    }
    (rt_bdd_snapshot_results(), rt_bdd_skipped_count())
}

#[test]
fn tagged_group_preserves_skip_governance() {
    if std::env::var_os("BDD_TAG_TEST_CHILD").is_none() {
        for profile in ["standard", "critical"] {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "tagged_group_preserves_skip_governance"])
                .env("BDD_TAG_TEST_CHILD", "1")
                .env("SIMPLE_SAFETY_PROFILE", profile)
                .status()
                .unwrap();
            assert!(status.success(), "{profile}");
        }
        return;
    }
    let critical = std::env::var("SIMPLE_SAFETY_PROFILE").unwrap() == "critical";
    let source = r#"
describe "outer", tag: ["fast"]:
    it "missing justification", tag: ["skip"]:
        expect(2).to_equal(2)
    it "ordinary":
        expect(3).to_equal(3)
"#;
    let ast = Parser::new(source).parse().unwrap();
    let meta = extract_file_test_meta(&ast.items, None);
    assert_eq!((meta.total_tests, meta.skipped_count), (2, 1));
    interpreter::clear_bdd_state();
    interpreter::evaluate_module(&ast.items).unwrap();
    let rows = interpreter::get_test_results();
    assert_eq!(rows.len(), 2);
    assert_eq!((rows[0].2, rows[0].3), (!critical, !critical));
    assert_eq!((rows[1].2, rows[1].3), (true, false));
    let expected = if critical { (vec![(2, 1)], 0) } else { (vec![(1, 0)], 1) };
    assert_eq!(run_jit(source), expected);
}
