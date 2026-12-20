use crate::{di, hir, mir};
use simple_parser::Parser;
/// Shared test utilities for compiler crate
use std::fs;
use tempfile::TempDir;

/// Run an assertion on a process-global counter without concurrent compiler
/// tests changing that counter. The exact child test must prove it ran.
pub(crate) fn in_isolated_test_process(module: &str, test: &str) -> bool {
    const CHILD: &str = "SIMPLE_TEST_ISOLATED_COUNTER_CHILD";
    let (_, module) = module.split_once("::").expect("test module has a crate prefix");
    let name = format!("{module}::{test}");
    let witness = format!("isolated counter test: {name}");
    if std::env::var(CHILD).as_deref() == Ok(name.as_str()) {
        eprintln!("{witness}");
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().expect("locate test harness"))
        .args(["--exact", &name, "--nocapture", "--test-threads=1"])
        .env(CHILD, &name)
        .output()
        .expect("run isolated counter test");
    assert!(output.status.success(), "isolated counter child failed: {output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).lines().any(|line| line == witness),
        "isolated counter test did not run: {output:?}"
    );
    false
}

/// Create a temporary test project directory with src/ subdirectory
pub fn create_test_project() -> TempDir {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();
    forget_probed_listings();
    dir
}

/// Drop this thread's memoized filesystem probes after a test creates a fresh
/// temp tree. On Windows a probe miss is answered from the parent's cached
/// directory listing (`fs_probe::listing_kind`), so once one temp project has
/// been resolved, the system temp directory's listing is frozen and every
/// later `TempDir` on the same thread reads as absent ("cannot resolve import:
/// module `a` not found"). Production clears these caches with the resolver
/// caches; a test that builds several projects in one thread must do the same.
pub fn forget_probed_listings() {
    crate::fs_probe::clear_fs_probe_cache();
}

// ============================================================================
// Parsing and Lowering Helpers
// ============================================================================

/// Parse source code and lower to HIR
pub fn parse_and_lower(source: &str) -> hir::HirModule {
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("Failed to parse");
    hir::lower(&ast).expect("Failed to lower to HIR")
}

/// Parse DI TOML configuration
pub fn parse_di_toml(toml_str: &str) -> di::DiConfig {
    let toml_value: toml::Value = toml::from_str(toml_str).expect("Failed to parse TOML");
    di::parse_di_config(&toml_value)
        .expect("Failed to parse DI config")
        .expect("Should have DI config")
}

/// Lower HIR to MIR with optional DI config
pub fn lower_to_mir(
    hir_module: &hir::HirModule,
    di_config: Option<di::DiConfig>,
) -> Result<mir::MirModule, mir::MirLowerError> {
    let lowerer = mir::MirLowerer::new()
        .with_di_config(di_config)
        .with_type_registry(&hir_module.types)
        .with_trait_infos(&hir_module.trait_infos);
    lowerer.lower_module(hir_module)
}

/// Parse source, lower to HIR, and lower to MIR with DI config
pub fn parse_and_lower_with_di(source: &str, di_toml: &str) -> Result<mir::MirModule, mir::MirLowerError> {
    let hir_module = parse_and_lower(source);
    let di_config = parse_di_toml(di_toml);
    lower_to_mir(&hir_module, Some(di_config))
}

/// Create empty DI config
pub fn empty_di_config() -> di::DiConfig {
    di::DiConfig {
        mode: di::DiMode::Hybrid,
        conventions: Default::default(),
        graph: None,
        roots: Vec::new(),
        scans: Vec::new(),
        loads: Vec::new(),
        runtime_slots: Vec::new(),
        profiles: std::collections::HashMap::new(),
        concurrent_backend: Default::default(),
    }
}

// ============================================================================
// Search Helpers
// ============================================================================

/// Find a function in HIR module by name
pub fn find_hir_function<'a>(module: &'a hir::HirModule, name: &str) -> Option<&'a hir::HirFunction> {
    module.functions.iter().find(|f| f.name == name)
}

/// Find a function in MIR module by name
pub fn find_mir_function<'a>(module: &'a mir::MirModule, name: &str) -> Option<&'a mir::MirFunction> {
    module.functions.iter().find(|f| f.name == name)
}

// ============================================================================
// Assertion Helpers
// ============================================================================

/// Assert that a function is marked as @inject in HIR
pub fn assert_inject(module: &hir::HirModule, function_name: &str) {
    let func =
        find_hir_function(module, function_name).unwrap_or_else(|| panic!("Function '{}' not found", function_name));
    assert!(func.inject, "Function '{}' should be marked as @inject", function_name);
}

/// Assert that MIR lowering fails with a message containing the expected text
pub fn assert_mir_error_contains(result: Result<mir::MirModule, mir::MirLowerError>, expected: &str) {
    match result {
        Ok(_) => panic!("Expected MIR lowering to fail, but it succeeded"),
        Err(e) => {
            let err_msg = format!("{:?}", e);
            assert!(
                err_msg.contains(expected),
                "Error message should contain '{}', but got: {}",
                expected,
                err_msg
            );
        }
    }
}

/// Assert that MIR lowering succeeds and module has functions
pub fn assert_mir_success(result: Result<mir::MirModule, mir::MirLowerError>) -> mir::MirModule {
    match result {
        Ok(module) => {
            assert!(!module.functions.is_empty(), "MIR module should have functions");
            module
        }
        Err(e) => panic!("Expected MIR lowering to succeed, but got error: {:?}", e),
    }
}
