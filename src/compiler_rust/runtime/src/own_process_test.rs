//! Test support: run one unit test in a process of its own.

/// True in the child, where the caller runs its body. In the parent this
/// re-executes the test binary for `test` alone, requires it to pass, and
/// answers false. Unlike `fork`, the child inherits no lock that another test
/// thread held, and process-wide counters belong to the one test.
pub(crate) fn in_own_process(test: &str) -> bool {
    const CHILD: &str = "SIMPLE_RUNTIME_OWN_PROCESS_TEST";
    if std::env::var(CHILD).as_deref() == Ok(test) {
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env(CHILD, test)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    // "1 passed" also catches a name that matches no test.
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{test} failed in its own process ({}):\n{stdout}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    false
}
