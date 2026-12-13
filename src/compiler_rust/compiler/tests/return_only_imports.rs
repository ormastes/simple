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
    load(
        "use pkg.required.{file_mode_bits}\nuse pkg.optional.{file_mode_bits}",
        "i64",
    )
    .unwrap();
}
