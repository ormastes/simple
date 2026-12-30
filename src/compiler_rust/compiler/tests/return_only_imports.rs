//! Imports that differ only in return type must not depend on load order.
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use std::collections::HashSet;
use std::fs;

fn load(imports: &str, parameter: &str) -> Result<(), String> {
    let root = tempfile::tempdir().unwrap();
    let pkg = root.path().join("src/pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("required.spl"),
        "fn file_mode_bits(path: text) -> i64:\n    420\n",
    )
    .unwrap();
    fs::write(
        pkg.join("optional.spl"),
        format!("fn file_mode_bits(path: {parameter}) -> i64?:\n    Some(256)\n"),
    )
    .unwrap();
    let main = pkg.join("main.spl");
    fs::write(
        &main,
        format!("{imports}\nfn main() -> i32:\n    return file_mode_bits(\"demo\") & 511\n"),
    )
    .unwrap();
    load_module_with_imports(&main, &mut HashSet::new())
        .map(|_| ())
        .map_err(|e| e.to_string())
}

#[test]
fn conflicting_selective_imports_are_rejected_in_both_orders() {
    let a = "use pkg.required.{file_mode_bits}";
    let b = "use pkg.optional.{file_mode_bits}";
    for imports in [format!("{a}\n{b}"), format!("{b}\n{a}")] {
        let err = load(&imports, "text").unwrap_err();
        assert!(
            err.contains("ambiguous import of `file_mode_bits`") && err.contains("return type"),
            "{err}"
        );
    }
}

#[test]
fn aliases_and_distinct_input_types_remain_valid() {
    load(
        "use pkg.required.{file_mode_bits}\nuse pkg.optional.{file_mode_bits as maybe_mode}",
        "text",
    )
    .unwrap();
    // Decision 31 (`seed_two_explicit_imports_of_one_name_last_wins_silently_2026-12-24`):
    // two explicit imports of one local name from different defining modules are
    // refused even when parameter types differ; distinct aliases above stay valid.
    let err = load(
        "use pkg.required.{file_mode_bits}\nuse pkg.optional.{file_mode_bits}",
        "i64",
    )
    .unwrap_err();
    assert!(err.contains("ambiguous import of `file_mode_bits`"), "{err}");
}

fn unflattened(imports: &str, nested: bool) -> Result<i32, String> {
    use simple_compiler::interpreter;
    use simple_parser::Parser;

    let dir = tempfile::tempdir().unwrap();
    for (name, result) in [("required", "i64:\n    420"), ("optional", "i64?:\n    Some(256)")] {
        fs::write(
            dir.path().join(format!("{name}.spl")),
            format!("fn file_mode_bits(path: text) -> {result}\n"),
        )
        .unwrap();
    }
    fs::write(
        dir.path().join("different.spl"),
        "fn file_mode_bits(path: i64) -> i64?:\n    Some(1)\n",
    )
    .unwrap();
    let source = if nested {
        fs::write(
            dir.path().join("client.spl"),
            format!("{imports}\nfn read() -> i64:\n    7\n"),
        )
        .unwrap();
        "use client.{read}\nmain = read()\n".to_string()
    } else {
        format!("{imports}\nmain = file_mode_bits(\"demo\") & 511\n")
    };
    let main = dir.path().join("main.spl");
    fs::write(&main, &source).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main));
    let ast = Parser::new(&source).parse().unwrap();
    let result = interpreter::evaluate_module(&ast.items).map_err(|e| e.to_string());
    interpreter::set_current_file(None);
    result
}

#[test]
fn runtime_imports_reject_return_only_collisions() {
    let a = "use required.{file_mode_bits}";
    let b = "use optional.{file_mode_bits}";
    for nested in [false, true] {
        for imports in [format!("{a}\n{b}"), format!("{b}\n{a}")] {
            let result = unflattened(&imports, nested);
            assert!(
                matches!(&result, Err(e) if e.contains("ambiguous import of `file_mode_bits`")
                && e.contains("return type")),
                "{imports} nested={nested}: {result:?}"
            );
        }
    }
}

#[test]
fn runtime_aliases_and_repeated_imports_remain_valid() {
    let a = "use required.{file_mode_bits}";
    let b = "use optional.{file_mode_bits as maybe_mode}";
    for imports in [format!("{a}\n{b}"), format!("{b}\n{a}"), format!("{a}\n{a}")] {
        assert_eq!(unflattened(&imports, false), Ok(420), "{imports}");
    }
}

#[test]
fn runtime_disjoint_parameters_do_not_conflict() {
    let imports = "use required.{file_mode_bits}\nuse different.{file_mode_bits}";
    assert_eq!(unflattened(imports, true), Ok(7));
}

#[test]
fn runtime_alias_collision_is_reported_at_the_local_name() {
    let imports = "use required.{file_mode_bits as mode}\nuse optional.{file_mode_bits as mode}";
    let result = unflattened(imports, true);
    assert!(
        matches!(&result, Err(e) if e.contains("ambiguous import of `mode`")),
        "{result:?}"
    );
}

#[test]
fn runtime_nested_distinct_aliases_are_valid() {
    let imports = "use optional.{file_mode_bits as mode}\nuse required.{file_mode_bits as required_mode}";
    assert_eq!(unflattened(imports, true), Ok(7));
}
