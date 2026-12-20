//! Exercise the resolver with a current file. Context-free lowering skips imports.
use simple_compiler::hir::{lower_with_context, LowerError};
use simple_parser::Parser;
use std::process::Command;

#[test]
fn unresolved_import_requires_explicit_opt_in() {
    const KEY: &str = "SIMPLE_ALLOW_UNRESOLVED_IMPORTS";
    const CHILD: &str = "SIMPLE_TEST_IMPORT_EXPECTATION";
    if let Ok(expected) = std::env::var(CHILD) {
        let file = std::env::current_dir().unwrap().join("main.spl");
        for path in ["missing_r100_import", "missing_r100_import.sub"] {
            let source = format!("use {path}.{{foo}}\nfn main() -> i64:\n    1\n");
            let ast = Parser::new(&source).parse().unwrap();
            let result = lower_with_context(&ast, &file);
            if expected == "allow" {
                result.unwrap();
            } else {
                assert!(matches!(result, Err(LowerError::UnresolvedImport { path: p, .. }) if p == path));
            }
        }
        return;
    }

    // Isolate each setting from the test runner and from other compiler tests.
    for value in [None, Some(""), Some("0"), Some("false"), Some("1")] {
        let mut child = Command::new(std::env::current_exe().unwrap());
        child
            .env_remove(KEY)
            .env("SIMPLE_NO_DEPRECATED_WARNINGS", "1")
            .env(CHILD, if value == Some("1") { "allow" } else { "reject" });
        if let Some(v) = value {
            child.env(KEY, v);
        }
        let output = child.output().unwrap();
        assert!(output.status.success(), "{KEY}={value:?}: {output:?}");
    }
}
