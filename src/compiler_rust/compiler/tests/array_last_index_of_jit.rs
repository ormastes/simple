//! Exercise typed reverse lookup through the interpreter, JIT and C runtime.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::path::PathBuf;

const SOURCE: &str = include_str!("../../../../test/fixtures/native/array_last_index_of/main.spl");

#[test]
fn array_last_index_of_interpreter() {
    let ast = Parser::new(SOURCE).parse().expect("fixture must parse");
    let mask = evaluate_module(&ast.items).expect("fixture must evaluate");
    assert_eq!(mask, 0, "interpreter failure mask");
}

#[test]
fn array_last_index_of_jit() {
    let ast = Parser::new(SOURCE).parse().expect("fixture must parse");
    let hir_module = hir::lower(&ast).expect("fixture must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("fixture must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    let mask = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(mask, 0, "JIT failure mask");
}

#[test]
fn array_last_index_of_native_cranelift() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let source = repo.join("test/fixtures/native/array_last_index_of");
    let temporary = tempfile::tempdir().unwrap();
    let executable = temporary.path().join(if cfg!(windows) { "probe.exe" } else { "probe" });
    std::env::set_var("SIMPLE_BOOTSTRAP", "1");
    std::env::set_var("SIMPLE_NO_STUB_FALLBACK", "1");
    let result = NativeProjectBuilder::new(repo, executable.clone())
        .config(NativeBuildConfig {
            backend: "cranelift".to_string(),
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temporary.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .unwrap_or_else(|e| panic!("native build must succeed: {e:?}"));
    assert_eq!(result.failed, 0, "failed units");
    let run = std::process::Command::new(executable).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "array-last-index-of PASS",
        "native stdout (status {})",
        run.status
    );
}

#[cfg(target_os = "linux")]
#[test]
fn pinned_reverse_lookup() {
    pinned_array_fixture("array_last_index_of", "array-last-index-of PASS");
}

#[cfg(target_os = "linux")]
#[test]
fn pinned_array_membership() {
    pinned_array_fixture("array_membership", "array-membership PASS");
}

#[cfg(target_os = "linux")]
fn pinned_array_fixture(fixture: &str, expected: &str) {
    let path = PathBuf::from("test/fixtures/native").join(fixture).join("main.spl");
    let (_temporary, executable) = compile_pinned(&path);
    let run = std::process::Command::new(executable).output().unwrap();
    assert!(run.status.success(), "pinned failure mask: {}", run.status);
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
}

#[cfg(target_os = "linux")]
#[test]
fn pinned_zero_divisor() {
    let path = std::path::Path::new("test/02_integration/compiler/hosted_simple_core_arithmetic/main.spl");
    let (_temporary, executable) = compile_pinned(path);
    let check = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..").join(path.with_file_name("check.shs"));
    let status = std::process::Command::new("sh").arg(check).arg(executable).status().unwrap();
    assert!(status.success(), "hosted arithmetic contract failed: {status}");
}

#[cfg(target_os = "linux")]
fn compile_pinned(relative: &std::path::Path) -> (tempfile::TempDir, PathBuf) {
    use simple_common::target::NativeCodegenBackend;
    use simple_compiler::linker::NativeBinaryOptions;
    use simple_compiler::pipeline::CompilerPipeline;
    use std::process::Command;

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let temporary = tempfile::tempdir().unwrap();
    let capsule = match std::env::var_os("SIMPLE_REVERSE_TEST_CAPSULE") {
        Some(path) => PathBuf::from(path),
        None => {
            let producer = repo.join("scripts/check/build-core-c-bootstrap-runtime-capsule.shs");
            let status = Command::new("sh")
                .arg(producer)
                .arg("--output")
                .arg(temporary.path())
                .status()
                .unwrap();
            assert!(status.success(), "capsule producer failed: {status}");
            temporary.path().join("core-c-bootstrap")
        }
    };
    let executable = temporary.path().join("pinned");
    let mut options = NativeBinaryOptions::new()
        .output(&executable)
        .backend(NativeCodegenBackend::Cranelift);
    options.select_core_c_capsule(&capsule).expect("verified C capsule");
    let source = repo.join(relative);
    CompilerPipeline::new()
        .unwrap()
        .compile_file_to_native_binary(&source, &executable, Some(options))
        .expect("compile against pinned C runtime");
    (temporary, executable)
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_zero_divisor_has_no_reporter_relocation() {
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
    use simple_compiler::codegen::Codegen;
    let source = "pub fn arithmetic(d: i64) -> i64:\n    126 / d + 127 % d\n";
    let ast = Parser::new(source).parse().unwrap();
    let module = mir::lower_to_mir(&hir::lower(&ast).unwrap()).unwrap();
    let bytes = Codegen::new().unwrap().compile_module(&module).unwrap();
    let file = object::File::parse(bytes.as_slice()).unwrap();
    assert!(file.symbols().any(|s| s.is_definition() && s.name().ok() == Some("arithmetic")));
    for (_, relocation) in file.sections().flat_map(|section| section.relocations()) {
        if let RelocationTarget::Symbol(index) = relocation.target() {
            assert_ne!(file.symbol_by_index(index).unwrap().name().unwrap(), "rt_trap_div_zero");
        }
    }
}
