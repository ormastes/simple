//! `pop`, `first` and `last` over element types that are no plain scalar, in
//! the JIT against the interpreter: a tested binding over a dict, and an
//! element that answers a test method itself (a `Result`, or a type that
//! declares `is_some`, `unwrap`, `expect` or `and_then`).
//! Bugs: seed_jit_if_val_over_optional_dict_binds_the_option_2026-12-24,
//! seed_jit_accessor_of_result_or_own_test_method_element_reads_as_option_2026-12-24.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

const OWN_METHODS: &str = "own true false 107\nown false false\nown direct true false false\n\
expect none\nexpect true true\nexpect ok\nexpect some\nexpect bound true 100\n\
node 1 5\nnode done\n\
result 5\nresult true 3\nresult some\nresult true\nresult true true";

fn source(path: &str) -> String {
    let path = format!("{}/../../../test/fixtures/{path}.spl", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).expect(&path)
}

/// What the program prints in the JIT. No fallback to the interpreter.
fn jit(path: &str) -> String {
    let ast = Parser::new(&source(path)).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("execute main") };
    rt_capture_stdout_stop().trim_end().to_string()
}

fn interpreted(path: &str) -> String {
    let ast = Parser::new(&source(path)).parse().expect("parse");
    rt_capture_stdout_start();
    let result = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop();
    result.expect("interpreter");
    out.trim_end().to_string()
}

#[test]
fn an_element_answers_only_the_test_method_it_declares() {
    let path = "compiler/seed_group2/empty_accessor/own_test_methods";
    assert_eq!(interpreted(path), OWN_METHODS, "interpreter");
    assert_eq!(jit(path), OWN_METHODS, "JIT");
}

#[test]
fn a_tested_binding_of_every_element_kind_agrees_with_the_interpreter() {
    let path = "compiler/seed_group2/empty_accessor/tested_elements";
    let oracle = interpreted(path);
    for line in ["dict first if val 1", "dict last coalesce 3", "dict pop none", "stored true true true true"] {
        assert!(oracle.lines().any(|l| l == line), "interpreter lacks `{line}`:\n{oracle}");
    }
    assert_eq!(jit(path), oracle);
}

#[test]
fn if_val_and_coalesce_over_an_optional_dict_give_the_dict() {
    assert_eq!(jit("repro/boot_seed/if_val_over_optional_dict"), "dict 1\ncoalesce 1");
}

/// `unwrap_or` on a tested binding of a Result stays the default for an absent
/// element; it is not `Result.unwrap_or`.
#[test]
fn unwrap_or_on_a_result_binding_is_the_default_for_an_absent_element() {
    let path = "compiler/seed_group2/empty_accessor/result_default";
    let expected = "5\nResult::Ok(7)\nResult::Ok(7)\nResult::Ok(1)\nResult::Ok(2)";
    assert_eq!(interpreted(path), expected);
    assert_eq!(jit(path), expected);
}

#[test]
fn unwrap_or_with_a_default_of_another_type_is_refused() {
    let ast = Parser::new(&source("compiler/seed_group2/empty_accessor/result_default_of_other_type"))
        .parse()
        .expect("parse");
    let error = hir::lower(&ast).expect_err("refused").to_string();
    assert!(error.contains("SPL-PAT-001"), "{error}");
}
