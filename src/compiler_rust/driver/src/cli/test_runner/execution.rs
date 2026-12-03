//! Test file execution logic.
//!
//! Handles running individual test files and parsing their output.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::runner::Runner;
use crate::cli::basic::with_strict_runtime_family_imports;
use super::types::{IndividualTestResult, TestFileResult, TestExecutionMode};
use super::build_cache::BuildCache;
use super::artifact::{ExecutionArtifacts, write_test_artifacts};
#[path = "scenario_artifacts.rs"]
mod scenario_artifacts;

use simple_compiler::i18n::clear_registry as clear_i18n_state;
use simple_compiler::interpreter::{
    clear_bdd_state, clear_class_instantiation_state, clear_effects_state, clear_interpreter_state, clear_io_state,
    clear_macro_state, clear_module_cache, clear_module_cache_selective, clear_net_state, clear_collection_registries,
    clear_ast_sffi_registries, clear_env_sffi_registry, clear_error_sffi_registry, clear_span_sffi_registry,
};
use simple_compiler::runtime_profile::profiler::clear_global_profiler;
use simple_compiler::layout_recorder::clear_recording;
use simple_runtime::value::clear_all_runtime_registries;
use simple_compiler::interpreter_sffi::clear_interpreter_state as clear_interp_sffi_state;
use simple_compiler::interpreter_sffi::clear_expr_registry;
use simple_compiler::hir::clear_hir_thread_arena;
use simple_compiler::mir::clear_mir_thread_arena;
use simple_compiler::codegen::clear_thread_buffer_pool;
use simple_compiler::interpreter::clear_pinned_strings;
use simple_compiler::interpreter::clear_concurrency_registries;
use simple_compiler::codegen::clear_cranelift_registries;
use simple_compiler::interpreter_sffi::clear_compiled_functions;
use simple_compiler::{set_watchdog_context, start_watchdog, stop_watchdog};
use simple_compiler::import_loader::collect_imported_module_paths;
use simple_common::fault_detection::{reset_timeout, set_stack_overflow_detection_enabled, reset_recursion_depth};
use simple_native_loader::default_runtime_provider;
use simple_runtime::loader::registry::ModuleRegistry;
use simple_runtime::value::{
    rt_bdd_clear_state, rt_bdd_snapshot_results, rt_capture_stderr_start, rt_capture_stderr_stop,
    rt_capture_stdout_start, rt_capture_stdout_stop, rt_set_args_vec,
};
use scenario_artifacts::write_scenario_manifest;
use crate::exec_core::run_main;

/// Default per-test timeout in seconds (overridable via SIMPLE_TEST_TIMEOUT env var).
///
/// QEMU-tagged specs (path under test/system/qemu/, or files containing `@qemu` /
/// `@tag:qemu` in the first ~4 KB) get a longer budget because they typically
/// run several `_run_qemu(arch)` invocations, each up to 15 s. Override the
/// QEMU-specific budget with `SIMPLE_QEMU_TEST_TIMEOUT_SECS` (default 240).
///
/// `# @timeout_secs <N>` header directive (raise-only): mirrors the pure-Simple
/// single-runner parser `spec_timeout_secs_directive` in
/// src/app/test_runner_new/test_runner_single.spl (kept in lockstep with its
/// sibling `_spec_timeout_secs_directive_text` in test_runner_client.spl): scan
/// for the first `# @timeout_secs ` occurrence, take the run of decimal digits
/// after it (0 when absent or digitless), and raise — never lower — the
/// computed budget when the declared value exceeds it. Long specs (e.g. KDF
/// iteration measurements) use this to raise the seed's bound the same way the
/// pure-Simple runner already allows.
fn per_test_timeout_secs(path: &Path) -> u64 {
    if let Ok(raw) = std::env::var("SIMPLE_TEST_TIMEOUT") {
        if let Ok(parsed) = raw.parse::<u64>() {
            return parsed;
        }
    }
    let mut base = if let Some(file_name) = path.file_name().and_then(|name| name.to_str()) {
        if file_name == "simpleos_guest_toolchain_live_spec.spl" || file_name == "ssh_live_login_in_qemu_spec.spl" {
            300
        } else {
            0
        }
    } else {
        0
    };
    if base == 0 {
        base = if is_qemu_spec(path) {
            std::env::var("SIMPLE_QEMU_TEST_TIMEOUT_SECS")
                .ok()
                .and_then(|v| v.parse::<u64>().ok())
                .unwrap_or(240)
        } else if path.components().any(|c| c.as_os_str() == "system") {
            120
        } else {
            60
        };
    }
    let declared = spec_timeout_secs_directive(path);
    if declared > base {
        base = declared;
    }
    base
}

/// Parse `# @timeout_secs <N>` from a spec (0 when absent/invalid), mirroring
/// `spec_timeout_secs_directive` in src/app/test_runner_new/test_runner_single.spl
/// exactly: first occurrence of the 16-byte key `# @timeout_secs `, then a run
/// of ASCII decimal digits; a non-digit (or digitless) tail yields 0.
fn spec_timeout_secs_directive(path: &Path) -> u64 {
    let Ok(content) = std::fs::read_to_string(path) else {
        return 0;
    };
    let key = "# @timeout_secs ";
    let Some(idx) = content.find(key) else {
        return 0;
    };
    let mut pos = idx + key.len();
    let bytes = content.as_bytes();
    let mut value: u64 = 0;
    let mut digits: u32 = 0;
    while pos < bytes.len() && bytes[pos].is_ascii_digit() {
        value = value.saturating_mul(10).saturating_add((bytes[pos] - b'0') as u64);
        digits += 1;
        pos += 1;
    }
    if digits == 0 {
        return 0;
    }
    value
}

/// Returns true if the spec is a QEMU-driven test (path under `test/system/qemu/`,
/// or first ~4 KB of the file contains `@qemu` / `@tag:qemu`).
fn is_qemu_spec(path: &Path) -> bool {
    let mut saw_test = false;
    for c in path.components() {
        let s = c.as_os_str();
        if s == "test" {
            saw_test = true;
        } else if saw_test && s == "qemu" {
            return true;
        }
    }
    if let Ok(mut f) = std::fs::File::open(path) {
        use std::io::Read;
        let mut buf = [0u8; 4096];
        if let Ok(n) = f.read(&mut buf) {
            if let Ok(text) = std::str::from_utf8(&buf[..n]) {
                if text.contains("@qemu") || text.contains("@tag:qemu") {
                    return true;
                }
            }
        }
    }
    false
}

/// Get current process RSS in bytes. Returns 0 on failure.
fn get_rss_bytes() -> u64 {
    #[cfg(target_os = "linux")]
    {
        if let Ok(contents) = std::fs::read_to_string("/proc/self/statm") {
            // statm fields: size resident shared text lib data dt (in pages)
            if let Some(resident_pages) = contents.split_whitespace().nth(1) {
                if let Ok(pages) = resident_pages.parse::<u64>() {
                    return pages * 4096; // page size
                }
            }
        }
    }
    0
}

/// Memory threshold in bytes above which we abort the test run (default: 4 GB).
/// Override with SIMPLE_TEST_MEMORY_LIMIT_MB env var. Set to 0 to disable.
fn memory_limit_bytes() -> u64 {
    std::env::var("SIMPLE_TEST_MEMORY_LIMIT_MB")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(4096)
        * 1024
        * 1024
}

/// Parse a BDD tally line of the exact shape `<int> example|examples,
/// <int> failure|failures`, with an optional trailing ` (NNms)` duration.
/// Returns `Some((total, failed))` only when the whole line is a tally;
/// anything else — in particular an example NAME that merely mentions
/// "example" and "failure" (doc/08_tracking/bug/spec_verdict_forgeable_from_example_name_2026-08-17.md)
/// — must not be read as a tally, or the file verdict becomes forgeable
/// from an example's name.
fn parse_bdd_tally_line(trimmed: &str) -> Option<(usize, usize)> {
    let mut body = trimmed;
    if let Some((head, dur)) = trimmed.rsplit_once(" (") {
        let inner = dur.strip_suffix(')')?;
        let dur_digits = inner.strip_suffix("ms").unwrap_or(inner);
        if dur_digits.is_empty() || !dur_digits.chars().all(|c| c.is_ascii_digit()) {
            return None;
        }
        body = head;
    }
    let (total_tok, rest) = body.split_once(", ")?;
    let (num, noun) = total_tok.split_once(' ')?;
    if noun != "example" && noun != "examples" {
        return None;
    }
    if num.is_empty() || !num.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let (fnum, fnoun) = rest.split_once(' ')?;
    if fnoun != "failure" && fnoun != "failures" {
        return None;
    }
    if fnum.is_empty() || !fnum.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    Some((num.parse().ok()?, fnum.parse().ok()?))
}

/// Parse test output to extract pass/fail counts
pub fn parse_test_output(output: &str) -> (usize, usize) {
    // Look for patterns like "N example(s), M failure(s)"
    // Sum all occurrences (each describe block outputs one)
    let mut total_passed = 0;
    let mut total_failed = 0;
    let mut summary_passed = None;
    let mut summary_failed = None;

    for line in output.lines() {
        let clean_line = strip_ansi_codes(line);
        let trimmed = clean_line.trim();

        if let Some(value) = trimmed.strip_prefix("Passed:") {
            summary_passed = value.trim().parse::<usize>().ok();
            continue;
        }
        if let Some(value) = trimmed.strip_prefix("Failed:") {
            summary_failed = value.trim().parse::<usize>().ok();
            continue;
        }

        // Pattern: "X example(s), Y failure(s)" — strict tally shape only,
        // so an example name containing both words is never counted.
        if let Some((total, failed)) = parse_bdd_tally_line(trimmed) {
            let passed = total.saturating_sub(failed);
            total_passed += passed;
            total_failed += failed;
        }
    }

    if let (Some(passed), Some(failed)) = (summary_passed, summary_failed) {
        return (passed, failed);
    }

    (total_passed, total_failed)
}

fn output_has_zero_pass_summary(output: &str) -> bool {
    let mut saw_passed_zero = false;
    let mut saw_failed_zero = false;

    for line in output.lines() {
        let clean_line = strip_ansi_codes(line);
        let trimmed = clean_line.trim();
        if trimmed == "Passed: 0" {
            saw_passed_zero = true;
        } else if trimmed == "Failed: 0" {
            saw_failed_zero = true;
        }
    }

    saw_passed_zero && saw_failed_zero
}

/// True when `output` contains a `report_spec_file_verdict` line
/// (`src/compiler_rust/driver/src/cli/basic.rs`) reporting `outcome=OK` and
/// `dropped=0`.
///
/// Mirror of `verdict_clean` in `src/app/test_runner_new/test_runner_single.spl`
/// — kept in sync deliberately, not shared code, because the two runners
/// parse independently. `outcome=OK` means the module ran to completion with
/// no error AFTER its BDD table was tallied; `dropped=0` means every declared
/// example actually ran. Only both together are positive evidence that a
/// non-zero exit code is unrelated to the spec's own correctness (the known
/// case: `describe(...)` as the tail expression of `fn main()` makes its
/// return value — an example count, not a status — the process exit code).
fn verdict_reports_clean_ok(output: &str) -> bool {
    for line in output.lines() {
        let clean_line = strip_ansi_codes(line);
        if clean_line.contains("SPEC FILE VERDICT:") {
            return clean_line.contains("outcome=OK") && clean_line.contains(" dropped=0");
        }
    }
    false
}

/// Reconcile a spec-file child process's exit status with its parsed
/// assertion tally, returning the (possibly bumped) failed count and an
/// optional diagnostic message.
///
/// A `simple run <spec>` child exiting non-zero is ALWAYS a real failure
/// signal — a segfault, an abort, or an explicit `exit(N)` for `N != 0`
/// after the spec's assertions already ran — UNLESS the child's own
/// `SPEC FILE VERDICT:` line reports `outcome=OK dropped=0`, which is the
/// one documented legitimate non-zero-exit shape (see
/// `verdict_reports_clean_ok`). The predecessor of this function
/// (`child_exit_error`, removed) only covers the *vacuous* case (no
/// assertions observed at all, left as an error with the count untouched so
/// a lone offending file still reads as `executed_nothing()` -> ERROR rather
/// than a false PASS or a miscounted FAIL). It silently dropped the exit
/// code whenever ANY assertion tally was parsed — including "N passed, 0
/// failed" — because `TestRunResult::success()` and every downstream
/// summary/artifact consult only `.failed`/`.passed`, never `.error`. A spec
/// that passes its assertions and then dies (crash, abort, stray `exit(N)`,
/// or a runtime error caught after the BDD table was tallied — proven to
/// still emit a verdict line, with `outcome=ERROR`) was therefore reported as
/// a clean PASS with rc=0.
/// See doc/08_tracking/bug/test_runner_trusts_verdict_over_nonzero_exit_ignoring_outcome_2026-09-01.md.
///
/// Legitimate zero-exit cases are unaffected (`exit_code == 0` is a no-op
/// here).
fn reconcile_child_exit_status(
    exit_code: i32,
    passed: usize,
    mut failed: usize,
    output: &str,
) -> (usize, Option<String>) {
    if exit_code == 0 {
        return (failed, None);
    }
    if failed == 0 && passed == 0 {
        // Vacuous: no assertions observed at all. Leave counts untouched so
        // the caller's executed_nothing() gate can classify this as ERROR
        // rather than a silently-invented pass or fail count.
        return (failed, Some(format!("Process exited with code {}", exit_code)));
    }
    if failed == 0 {
        if verdict_reports_clean_ok(output) {
            // The child's own driver epilogue confirms the module ran to
            // completion with no error after the BDD table was tallied, and
            // dropped nothing. The non-zero exit is the known
            // describe-as-tail-expression artifact, not a real failure.
            return (failed, None);
        }
        // The parsed tally says every assertion passed, yet the process
        // still exited non-zero with no clean-OK verdict backing it up. The
        // assertion tally is not the whole verdict: force this file to
        // FAILED instead of laundering the crash/abort/explicit-exit/runtime
        // error into a green result.
        failed = 1;
        return (
            failed,
            Some(format!(
                "Process exited with code {} after all {} assertion(s) reported passing — \
                 a non-zero exit after assertions ran (crash, abort, explicit exit(N), or a \
                 runtime error) is a failure regardless of the assertion tally",
                exit_code, passed
            )),
        );
    }
    // Already carries at least one parsed failure; the exit code adds no
    // new information the caller doesn't already have from `failed > 0`.
    (failed, None)
}

fn fallback_counts_from_output(
    output: &str,
    exit_code: i32,
    options: &super::types::TestOptions,
) -> (usize, usize, usize) {
    let (passed, failed) = parse_test_output(output);
    if passed != 0 || failed != 0 {
        return (passed, failed, 0);
    }

    if exit_code == 0
        && (options.only_slow || options.only_skipped || options.list_ignored || output_has_zero_pass_summary(output))
    {
        return (0, 0, 0);
    }

    if exit_code == 0 {
        (1, 0, 0)
    } else {
        (0, 1, 0)
    }
}

fn enforce_assert_ran(
    mut result: TestFileResult,
    options: &super::types::TestOptions,
    observed_bdd_groups: usize,
) -> TestFileResult {
    if !options.assert_ran || result.failed > 0 || result.error.is_some() {
        return result;
    }

    if !result.individual_results.is_empty() || observed_bdd_groups > 0 || (result.skipped > 0 && result.passed == 0) {
        return result;
    }

    result.passed = 0;
    result.failed = 1;
    result.error = Some("--assert-ran: no executed BDD examples were observed; refusing synthetic pass".to_string());
    result
}

/// Fail a spec file that executed FEWER examples than it unconditionally declares.
///
/// A statement that aborts inside a `describe` body at registration time silently
/// truncates that group and erases every later top-level `describe`. On the
/// `simple test` path the file then reports only the examples that survived, all
/// green, and lands in `Results: N total, M passed, K failed` as a pass. Measured
/// on a five-example fixture whose second `describe` body opens with a bare
/// `return`: 3 of 5 executed, all green, exit 0.
///
/// `declared` comes from `unconditional_example_floor` — a strict lower bound
/// that counts only examples reachable through module-level statements and
/// `describe`/`context` bodies. Conditional generation (`if cfg:`, `for`),
/// runtime expansion (`it_behaves_like`), and skip/pending forms all contribute
/// zero, so `executed < floor` cannot be produced by any legitimate spec shape.
/// See `doc/08_tracking/bug/silently_dropped_spec_examples_2026-08-04.md`.
///
/// The file is turned into a FAILED file rather than getting a new output line,
/// so the `Results: N total, M passed, K failed` contract is unchanged: a spec
/// that dropped examples simply counts as failed, which is what it is.
fn enforce_no_dropped_examples(mut result: TestFileResult) -> TestFileResult {
    // Never overwrite an existing failure or error: a real diagnosis outranks
    // this one, and a file that already failed needs no extra reason.
    if result.failed > 0 || result.error.is_some() {
        return result;
    }
    let executed = result.individual_results.len();
    // No examples recorded at all: that is the `--assert-ran` guard's job, and
    // the many non-BDD execution modes reaching this function legitimately record
    // nothing. Only a partially-executed file is diagnosable here.
    if executed == 0 {
        return result;
    }
    let declared = match declared_example_floor(&result.path) {
        Some(n) => n,
        // A measurement we could not take is never turned into a drop report.
        None => return result,
    };
    if executed >= declared {
        return result;
    }

    let dropped = declared - executed;
    result.passed = 0;
    result.failed = 1;
    result.error = Some(format!(
        "DROPPED: {} of {} unconditionally-declared example(s) never executed \
         ({} ran). A describe/it block was skipped — typically a module-load or \
         registration failure inside a describe body. The examples that did run \
         are NOT a verdict for this file.",
        dropped, declared, executed
    ));
    result
}

/// Unconditional example floor for `path`, or `None` if it cannot be measured.
///
/// Gated on a cheap substring probe so non-spec files are never re-parsed.
fn declared_example_floor(path: &Path) -> Option<usize> {
    let extension = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    if !matches!(extension, "spl" | "simple" | "sscript" | "") {
        return None;
    }
    let source = std::fs::read_to_string(path).ok()?;
    if !source.contains("describe")
        && !source.contains("context")
        && !source.contains("feature")
        && !source.contains("scenario")
        && !source.contains("it ")
        && !source.contains("it(")
    {
        return Some(0);
    }
    let mut parser = simple_parser::Parser::new(&source);
    let ast = parser.parse().ok()?;
    Some(simple_parser::test_analyzer::unconditional_example_floor(&ast.items))
}

/// Derive (passed, failed, skipped) counts for in-process compile-mode runs
/// (SMF, native-in-process). Prefers the authoritative BDD snapshot
/// (`rt_bdd_snapshot_results`) when present, since `rt_bdd_describe_end` writes
/// its `"X examples, Y failures"` line via Rust `println!` which bypasses the
/// Simple-side stdout capture buffer — leaving `parse_test_output` blind in
/// compile mode and historically producing false-green outer summaries even
/// when the inner BDD reporter went RED.
fn derive_counts_from_bdd_snapshot(
    bdd_snapshot: &[(usize, usize)],
    individual_results: &[IndividualTestResult],
    combined_output: &str,
    exit_code: i32,
    options: &super::types::TestOptions,
) -> (usize, usize, usize) {
    if !bdd_snapshot.is_empty() {
        let mut total = 0usize;
        let mut failed = 0usize;
        for (t, f) in bdd_snapshot.iter() {
            total += *t;
            failed += *f;
        }
        let passed = total.saturating_sub(failed);
        // BDD snapshot doesn't track skipped separately; preserve any skipped
        // count that scenario parsing surfaced from the output.
        let skipped = individual_results.iter().filter(|r| r.skipped).count();
        return (passed, failed, skipped);
    }

    if !individual_results.is_empty() {
        let p = individual_results.iter().filter(|r| r.passed && !r.skipped).count();
        let f = individual_results.iter().filter(|r| !r.passed).count();
        let s = individual_results.iter().filter(|r| r.skipped).count();
        return (p, f, s);
    }

    fallback_counts_from_output(combined_output, exit_code, options)
}

/// Parse individual test results from BDD output (✓/✗/○ lines)
pub fn parse_individual_results(output: &str) -> Vec<IndividualTestResult> {
    let mut results = Vec::new();
    let mut current_group = Vec::<String>::new();

    for line in output.lines() {
        let clean = strip_ansi_codes(line);
        let trimmed = clean.trim();

        if let Some(stripped) = trimmed.strip_prefix("✓ ") {
            if stripped == "All tests passed!" {
                continue;
            }
            let name = stripped.to_string();
            results.push(IndividualTestResult {
                name,
                group: current_group.join(" > "),
                passed: true,
                skipped: false,
            });
        } else if let Some(stripped) = trimmed.strip_prefix("✗ ") {
            if stripped == "Some tests failed" {
                // Final run-summary banner (test_output.rs print_summary_text),
                // not an individual test result.
                continue;
            }
            let name = stripped.to_string();
            results.push(IndividualTestResult {
                name,
                group: current_group.join(" > "),
                passed: false,
                skipped: false,
            });
        } else if let Some(stripped) = trimmed.strip_prefix("○ ") {
            let name = stripped.trim_end_matches(" (skipped)").to_string();
            results.push(IndividualTestResult {
                name,
                group: current_group.join(" > "),
                passed: true,
                skipped: true,
            });
        } else if !trimmed.is_empty()
            && !trimmed.contains("examples")
            && !trimmed.contains("failure")
            && !trimmed.starts_with("running")
            && !trimmed.starts_with("[")
        {
            // This is likely a describe/context group header
            // Use indentation to determine nesting level
            let indent_level = (clean.len() - clean.trim_start().len()) / 2;
            current_group.truncate(indent_level);
            if current_group.len() == indent_level {
                current_group.push(trimmed.to_string());
            }
        }
    }

    results
}

/// Strip ANSI escape codes from a string
fn strip_ansi_codes(s: &str) -> String {
    let mut result = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();

    while let Some(c) = chars.next() {
        if c == '\x1b' {
            // Skip escape sequence: ESC [ ... m
            if chars.peek() == Some(&'[') {
                chars.next(); // consume '['
                              // Skip until 'm' or end
                while let Some(&ch) = chars.peek() {
                    chars.next();
                    if ch == 'm' {
                        break;
                    }
                }
            }
        } else {
            result.push(c);
        }
    }

    result
}

pub(crate) fn artifact_dir_for_test(path: &Path) -> PathBuf {
    // Strip absolute prefix (relative to CWD) so that PathBuf::join doesn't
    // discard "build/test-artifacts/" when given an absolute path.
    let path = if path.is_absolute() {
        std::env::current_dir()
            .ok()
            .and_then(|cwd| path.strip_prefix(&cwd).ok().map(|p| p.to_path_buf()))
            .unwrap_or_else(|| path.to_path_buf())
    } else {
        path.to_path_buf()
    };

    // Note: .replace("test/", "") is greedy — it also strips "test/" from
    // substrings (e.g. "contest/" → "con"). Pre-existing behavior, not changed.
    let relative = path
        .to_string_lossy()
        .replace("simple/std_lib/test/", "")
        .replace("test/", "")
        .replace("_spec.spl", "")
        .replace("_test.spl", "")
        .replace(".spl", "");
    PathBuf::from("build/test-artifacts").join(relative)
}

#[allow(clippy::too_many_arguments)] // reason: all 8 fields are distinct test-result slots; a struct would be over-engineering for a single call site
pub(crate) fn write_artifact_bundle(
    path: &Path,
    passed: usize,
    failed: usize,
    skipped: usize,
    ignored: usize,
    duration_ms: u64,
    error: Option<&str>,
    output: Option<&str>,
) {
    let dir = artifact_dir_for_test(path);
    if fs::create_dir_all(&dir).is_err() {
        return;
    }

    let mut summary = String::new();
    summary.push_str(&format!("spec: {}\n", path.display()));
    summary.push_str(&format!("passed: {}\n", passed));
    summary.push_str(&format!("failed: {}\n", failed));
    summary.push_str(&format!("skipped: {}\n", skipped));
    summary.push_str(&format!("ignored: {}\n", ignored));
    summary.push_str(&format!("duration_ms: {}\n", duration_ms));
    if let Some(err) = error {
        summary.push_str(&format!("error: {}\n", err));
    }
    if output.is_some() {
        summary.push_str("Individual Results:\n");
    }
    let _ = fs::write(dir.join("summary.txt"), summary);

    if let Some(output) = output {
        let _ = fs::write(dir.join("output.log"), output);
    }
}

/// Run a single test file with options (wrapper for compatibility)
pub fn run_test_file_with_options(path: &Path, options: &super::types::TestOptions) -> TestFileResult {
    if options.safe_mode {
        run_test_file_safe_mode(path, options)
    } else {
        run_test_file(path, options)
    }
}

/// Run a single test file with a fresh Runner to prevent memory leaks.
///
/// Creates a new Runner per test so that the GC allocator, SmfLoader, and all
/// internal compiler state are dropped after each test. Combined with explicit
/// cleanup of thread-local registries, this prevents both inter-test accumulation
/// and intra-test leaks from persisting across test files.
pub fn run_test_file(path: &Path, options: &super::types::TestOptions) -> TestFileResult {
    let start = Instant::now();

    // Check RSS BEFORE starting the test. If memory is already above limit,
    // refuse to start another test to prevent OOM.
    let rss_before = get_rss_bytes();
    let mem_limit = memory_limit_bytes();
    if mem_limit > 0 && rss_before > mem_limit {
        eprintln!(
            "[ABORT] RSS {}MB already exceeds limit {}MB before starting {} — stopping test run",
            rss_before / (1024 * 1024),
            mem_limit / (1024 * 1024),
            path.display(),
        );
        return TestFileResult {
            path: path.to_path_buf(),
            passed: 0,
            failed: 1,
            skipped: 0,
            ignored: 0,
            duration_ms: 0,
            error: Some(format!(
                "MEMORY LIMIT ABORT: RSS {}MB exceeds {}MB limit before test start",
                rss_before / (1024 * 1024),
                mem_limit / (1024 * 1024),
            )),
            individual_results: vec![],
        };
    }

    // Enable stack overflow detection for tests even in release builds.
    // This catches infinite recursion before it overflows the OS stack.
    set_stack_overflow_detection_enabled(true);
    reset_recursion_depth();

    // Clear essential interpreter state to prevent leaks between tests.
    // Use a full module-cache clear for interpreter-mode test files. Selective
    // stdlib cache retention can preserve stale module-level state across
    // `simple test` runs that direct `simple run` does not carry, which makes
    // hosted concurrency specs diverge from the plain interpreter path.
    clear_interpreter_state();
    clear_bdd_state();
    clear_module_cache();
    clear_class_instantiation_state();
    clear_macro_state();
    clear_effects_state();
    clear_io_state();
    clear_net_state();
    clear_all_runtime_registries();
    clear_collection_registries();
    clear_env_sffi_registry();
    clear_error_sffi_registry();
    clear_interp_sffi_state();
    clear_expr_registry();
    clear_thread_buffer_pool();
    clear_pinned_strings();
    clear_concurrency_registries();

    // Skip non-essential clears for interpreter-mode tests:
    // - clear_hir_thread_arena: HIR not used in interpreter path
    // - clear_mir_thread_arena: MIR not used in interpreter path
    // - clear_cranelift_registries: Cranelift not used in interpreter
    // - clear_compiled_functions: no compilation in interpreter
    // - clear_i18n_state: i18n state is idempotent across tests
    // - clear_ast_sffi_registries: AST SFFI is internal, rarely leaks
    // - clear_span_sffi_registry: span tracking has negligible state
    // - clear_global_profiler: profiling disabled during tests
    // - clear_recording: recording disabled during tests

    // Force the system allocator to return freed memory to the OS.
    // Only do this every 50 tests to avoid per-test overhead (~1ms each).
    static TEST_COUNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let count = TEST_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    #[cfg(target_os = "linux")]
    if count.is_multiple_of(50) {
        unsafe {
            libc::malloc_trim(0);
        }
    }

    // Create a fresh Runner per test so ExecCore/GcAllocator/SmfLoader don't accumulate.
    let runner = create_test_runner(options);

    // Start per-test watchdog timer so infinite loops trigger TimeoutExceeded.
    // Tag the watchdog context with the spec path so a kill writes the path
    // into crash_<PID>.log (otherwise the log only carries PID, making it
    // impossible to tell which spec timed out in a multi-spec run).
    let timeout_secs = per_test_timeout_secs(path);
    set_watchdog_context(Some(path.display().to_string()));
    start_watchdog(timeout_secs);

    // catch_unwind catches panics (including stack overflows on some platforms)
    // so that a single crashing test doesn't abort the whole test suite.
    // Use run_file_interpreted() instead of run_file() because the default JIT
    // (Cranelift) crashes on some patterns (large functions with many var mutations
    // + string interpolation). The `run` command also uses interpreted mode for .spl files.
    //
    // Preprocess _spec.spl files only for legacy infix matcher spellings like
    // `expect value to_equal 1`. Native interpreter-mode method-form matchers
    // such as `expect(value).to_equal(1)` are part of the public `std.spec`
    // surface and should run unchanged here. Rewriting method-form assertions
    // into infix `expect a == b` changes interpreter behavior for some stateful
    // scheduler reads, while the original method-form path already works under
    // direct `simple run`.
    let exec_path_buf: PathBuf;
    let exec_path_ref: &Path = match preprocess_matchers_only(path) {
        Ok(pp) => {
            exec_path_buf = pp;
            exec_path_buf.as_path()
        }
        Err(_) => path,
    };
    let strict_runtime_family = options.strict_runtime_family_imports();
    let run_result: Result<i32, String> = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        with_strict_runtime_family_imports(strict_runtime_family, || runner.run_file_interpreted(exec_path_ref))
    })) {
        Ok(inner) => inner,
        Err(panic_info) => {
            let msg = if let Some(s) = panic_info.downcast_ref::<String>() {
                s.clone()
            } else if let Some(s) = panic_info.downcast_ref::<&str>() {
                s.to_string()
            } else {
                "test panicked (possible stack overflow)".to_string()
            };
            Err(msg)
        }
    };

    // Stop watchdog and reset the timeout flag for the next test.
    stop_watchdog();
    set_watchdog_context(None);
    reset_timeout();

    // Check RSS after the test. If memory grew beyond the limit, report the
    // test as an OOM failure. This prevents a single leaky test from bringing
    // down the whole test run.
    let rss_after = get_rss_bytes();
    let mem_limit = memory_limit_bytes();
    if rss_after > mem_limit {
        let duration_ms = start.elapsed().as_millis() as u64;
        eprintln!(
            "[WARN] RSS after test {} is {}MB (limit {}MB) — aborting test run",
            path.display(),
            rss_after / (1024 * 1024),
            mem_limit / (1024 * 1024),
        );
        return TestFileResult {
            path: path.to_path_buf(),
            passed: 0,
            failed: 1,
            skipped: 0,
            ignored: 0,
            duration_ms,
            error: Some(format!(
                "MEMORY LIMIT: RSS {}MB exceeds {}MB limit",
                rss_after / (1024 * 1024),
                mem_limit / (1024 * 1024),
            )),
            individual_results: vec![],
        };
    }

    match run_result {
        Ok(exit_code) => {
            let duration_ms = start.elapsed().as_millis() as u64;

            // Collect individual test results from the BDD framework
            let bdd_results = simple_compiler::interpreter::get_test_results();
            let individual_results: Vec<IndividualTestResult> = bdd_results
                .iter()
                .map(|(group, name, passed, skipped)| IndividualTestResult {
                    name: name.clone(),
                    group: group.clone(),
                    passed: *passed,
                    skipped: *skipped,
                })
                .collect();

            // Derive counts from individual results if available, otherwise fall back to exit code
            let (passed, failed, skipped) = if !individual_results.is_empty() {
                let p = individual_results.iter().filter(|r| r.passed && !r.skipped).count();
                let f = individual_results.iter().filter(|r| !r.passed).count();
                let s = individual_results.iter().filter(|r| r.skipped).count();
                (p, f, s)
            } else if exit_code == 0 {
                (1, 0, 0)
            } else {
                (0, 1, 0)
            };

            let result = TestFileResult {
                path: path.to_path_buf(),
                passed,
                failed,
                skipped,
                ignored: 0,
                duration_ms,
                error: None,
                individual_results,
            };
            // Drop check first: a file that silently lost examples must not be
            // able to satisfy the assert-ran guard with the survivors.
            enforce_assert_ran(enforce_no_dropped_examples(result), options, 0)
        }
        Err(e) => {
            let duration_ms = start.elapsed().as_millis() as u64;
            let error_msg = e.to_string();

            // Detect timeout errors and provide a clear message.
            let is_timeout = error_msg.contains("timeout") || error_msg.contains("Timeout");
            let error_display = if is_timeout {
                format!("TIMEOUT after {}s: {}", timeout_secs, error_msg)
            } else {
                error_msg
            };

            TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms,
                error: Some(error_display),
                individual_results: vec![],
            }
        }
    }
}

/// Run a single test file in a separate process with timeout (safe mode)
// TODO(bootstrap): For system tests, use simple_new (bin/wrappers/simple_new) to test
//                  the full Simple CLI stack once the self-hosting compiler is ready.
pub fn run_test_file_safe_mode(path: &Path, options: &super::types::TestOptions) -> TestFileResult {
    let start = Instant::now();

    // Find the simple binary path
    // TODO(bootstrap): Use simple_new for system tests (test/system/*) to verify full CLI
    let simple_binary = find_simple_binary();

    // Prepare environment variables
    let mut env_vars = Vec::new();

    // Check and propagate test mode environment variables
    if let Ok(mode) = std::env::var("SIMPLE_TEST_MODE") {
        env_vars.push(("SIMPLE_TEST_MODE", mode));
    }
    if let Ok(filter) = std::env::var("SIMPLE_TEST_FILTER") {
        env_vars.push(("SIMPLE_TEST_FILTER", filter));
    }
    if let Ok(show_tags) = std::env::var("SIMPLE_TEST_SHOW_TAGS") {
        env_vars.push(("SIMPLE_TEST_SHOW_TAGS", show_tags));
    }

    // Build command - run the spec directly. Re-entering `simple test` here
    // recursively creates more test runners for the same file.
    let mut cmd = Command::new(&simple_binary);
    cmd.args(build_safe_mode_child_args(path, options))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // Child specs are fresh Simple processes. Do not inherit the parent's
    // stack-trampoline marker or they will skip the large-stack main thread.
    cmd.env_remove("_SIMPLE_STACK_SET");

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }

    // Set environment variables
    for (key, val) in &env_vars {
        cmd.env(key, val);
    }

    // Spawn the process
    let child = match cmd.spawn() {
        Ok(child) => child,
        Err(e) => {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(format!("Failed to spawn process: {}", e)),
                individual_results: vec![],
            };
        }
    };

    // Wait for process with timeout
    let timeout_duration = Duration::from_secs(options.safe_mode_timeout);
    let wait_result = wait_with_timeout(child, timeout_duration, cfg!(unix));

    let duration_ms = start.elapsed().as_millis() as u64;

    match wait_result {
        Ok((exit_code, stdout, stderr)) => {
            // Combine stdout and stderr for output parsing
            let combined_output = format!("{}\n{}", stdout, stderr);

            // Parse individual test results from BDD output
            let individual_results = parse_individual_results(&combined_output);

            // Derive counts from individual results if available
            let (passed, failed, skipped) = if !individual_results.is_empty() {
                let p = individual_results.iter().filter(|r| r.passed && !r.skipped).count();
                let f = individual_results.iter().filter(|r| !r.passed).count();
                let s = individual_results.iter().filter(|r| r.skipped).count();
                (p, f, s)
            } else {
                // Fall back to summary line parsing
                fallback_counts_from_output(&combined_output, exit_code, options)
            };

            let (failed, exit_error) = reconcile_child_exit_status(exit_code, passed, failed, &combined_output);
            let result = TestFileResult {
                path: path.to_path_buf(),
                passed,
                failed,
                skipped,
                ignored: 0,
                duration_ms,
                error: exit_error,
                individual_results,
            };
            let result = enforce_assert_ran(result, options, 0);
            emit_scenario_artifacts(path, &result);
            emit_test_artifacts(
                path,
                &result,
                ExecutionArtifacts {
                    stdout: Some(&stdout),
                    stderr: Some(&stderr),
                    combined: Some(&combined_output),
                    log_note: None,
                },
            );
            result
        }
        Err(e) => {
            let result = TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms,
                error: Some(e),
                individual_results: vec![],
            };
            emit_scenario_artifacts(path, &result);
            emit_test_artifacts(path, &result, ExecutionArtifacts::none());
            result
        }
    }
}

fn build_safe_mode_child_args(path: &Path, options: &super::types::TestOptions) -> Vec<String> {
    let child_path = preprocess_matchers_only(path).unwrap_or_else(|_| path.to_path_buf());
    let mut args = vec!["run".to_string(), child_path.display().to_string()];

    if let Some(mode) = options.execution_mode.cli_value() {
        args.push(format!("--mode={}", mode));
    }
    if let Some(target) = &options.target {
        args.push(format!("--target={}", target));
    }

    if options.gc_log {
        args.push("--gc-log".to_string());
    }
    if options.gc_off {
        args.push("--gc=off".to_string());
    }
    if options.only_slow {
        args.push("--only-slow".to_string());
    }
    if options.only_skipped {
        args.push("--only-skipped".to_string());
    }
    if options.show_tags {
        args.push("--show-tags".to_string());
    }
    if options.fail_fast {
        args.push("--fail-fast".to_string());
    }
    if options.no_cache {
        args.push("--no-cache".to_string());
    }
    if options.no_db {
        args.push("--no-db".to_string());
    }
    if let Some(tag) = &options.tag {
        args.push("--tag".to_string());
        args.push(tag.clone());
    }
    if let Some(seed) = options.seed {
        args.push("--seed".to_string());
        args.push(seed.to_string());
    }

    args
}

fn emit_test_artifacts(path: &Path, result: &TestFileResult, artifacts: ExecutionArtifacts<'_>) {
    if let Err(e) = write_test_artifacts(path, result, artifacts) {
        eprintln!("[WARN] Failed to write test artifacts for {}: {}", path.display(), e);
    }
}

fn emit_scenario_artifacts(path: &Path, result: &TestFileResult) {
    if result.individual_results.is_empty() {
        return;
    }

    if let Err(e) = write_scenario_manifest(path, &result.individual_results) {
        eprintln!(
            "[WARN] Failed to write scenario artifact manifest for {}: {}",
            path.display(),
            e
        );
    }
}

/// Inline shim for the small set of `std.spec` helper functions that the
/// HIR-level BDD recognizer does NOT intercept (it only intercepts
/// `describe`/`context`/`it`/`test`/`example`/`specify`/`expect`/
/// `before_each`/`after_each`). Without this shim, calling `pending(...)`,
/// `skip(...)`, `skip_it(...)`, `check(...)`, or `check_msg(...)` in compile
/// mode produces an SMF reloc error (`Undefined symbol: <name>`) because the
/// `std.spec` library is not linked into the test binary.
///
/// `pending` / `skip` / `skip_it` print a marker line and increment no
/// counters — the HIR-built-in `rt_bdd_describe_*` accounting still runs the
/// surrounding describe block correctly and the test is reported in the
/// "X examples, Y failures" summary that the test runner parses. `check` /
/// `check_msg` route to `rt_bdd_expect_truthy` via the HIR `expect` recognizer
/// so a failing `check(false)` correctly trips the BDD failure state.
const SPIPE_INLINE_HELPERS: &str = r#"
# === spipe inline helpers (R2-broader fix; compile-mode only) ===
extern fn rt_bdd_expect_truthy(value)

fn expect(value):
    rt_bdd_expect_truthy(value)

fn step(description: text):
    if description == "":
        return

fn pending(name: text):
    print "    {name} ... pending"

fn skip(name: text, reason: text):
    print "    {name} ... skipped ({reason})"

fn skip_it(name: text, block: fn()):
    print "    {name} ... skipped (compiled-only)"

fn check(condition: bool):
    expect condition

fn check_msg(condition: bool, message: text):
    if not condition:
        print "    check failed: {message}"
    expect condition

fn fail_assertion(message: text):
    print "    assertion failed: {message}"
    expect false

fn fail_test(message: text):
    fail_assertion(message)

fn assert_eq(a, b):
    expect a == b

fn assert_ne(a, b):
    expect a != b

fn assert_true(value):
    expect value

fn assert_false(value):
    expect not value

fn assert_nil(value):
    expect value == nil

fn assert_not_nil(value):
    expect value != nil

fn pending_on(name: text, deps: text, block: fn()):
    it(name, block)

fn pending_skip(name: text, deps: text):
    print "    {name} ... pending (waiting on: {deps})"
# === end spipe inline helpers ===
"#;

/// Rewrite `expect <a> <matcher> <b>` infix forms (legacy specs) into the
/// `expect(a).to_<matcher>(b)` method form so the later method-rewrite pass
/// can fold them into primitive `expect a <op> b` HIR forms.
fn rewrite_infix_expect_line(line: &str) -> String {
    let trimmed = line.trim();
    if !trimmed.starts_with("expect ") || trimmed.starts_with("expect(") {
        return line.to_string();
    }
    for matcher in ["to_equal", "to_be", "to_contain", "to_start_with", "to_end_with"] {
        let needle = format!(" {} ", matcher);
        if let Some(split_at) = trimmed.find(&needle) {
            let actual = trimmed["expect ".len()..split_at].trim();
            let expected = trimmed[split_at + needle.len()..].trim();
            if actual.is_empty() || expected.is_empty() {
                return line.to_string();
            }
            let indent_len = line.len().saturating_sub(line.trim_start().len());
            let indent = &line[..indent_len];
            return format!("{indent}expect({actual}).{matcher}({expected})");
        }
    }
    line.to_string()
}

/// Rewrite `expect(actual).to_<matcher>(expected)` calls into the equivalent
/// infix `expect <actual> <op> <expected>` form that the compiler's HIR-level
/// BDD recognizer (see `stmt_lowering.rs::try_lower_bdd_statement`) lowers
/// into a real `rt_bdd_expect_*` builtin call.
///
/// Background (R2-broader, 2026-04-25):
///   - In compiled mode, `describe`/`it`/`expect` are intercepted at HIR
///     lowering and never reach user-defined `fn expect`. The HIR turns
///     `expect a == b` into `rt_bdd_expect_eq_rv(a, b)` and `expect <expr>`
///     into `rt_bdd_expect_truthy_rv(<expr>)` — both of which actually
///     trip BDD failure state at runtime.
///   - But `expect(actual).to_equal(expected)` lowers to
///     `rt_bdd_expect_truthy_rv(actual).to_equal(expected)`, which crashes
///     because the builtin returns nil — and the matcher is never linked.
///   - Strategy: textually rewrite `expect(a).to_equal(b)` → `expect a == b`
///     so the HIR fast-path fires correctly.
///
/// Only the small set of matchers actually used by crypto KATs is rewritten.
/// Anything else falls through to the original expression and will emit a
/// link-time error (better than a silent false-green).
fn rewrite_method_expect_line(line: &str) -> String {
    let trimmed_start = line.trim_start();
    if !trimmed_start.starts_with("expect(") && !trimmed_start.starts_with("expect (") {
        return line.to_string();
    }
    let indent_len = line.len().saturating_sub(trimmed_start.len());
    let indent = &line[..indent_len];
    let rest_after_expect = &trimmed_start["expect".len()..];
    let after_open_paren = rest_after_expect.trim_start();
    if !after_open_paren.starts_with('(') {
        return line.to_string();
    }
    let inner = &after_open_paren[1..];
    // Find the matching close paren for the actual-arg expression.
    let mut depth = 1i32;
    let mut end = None;
    for (i, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(actual_end) = end else {
        return line.to_string();
    };
    let actual = inner[..actual_end].trim();
    let after_actual = inner[actual_end + 1..].trim_start();
    if !after_actual.starts_with('.') {
        return line.to_string();
    }
    let after_dot = &after_actual[1..];
    // Detect optional `not_().` prefix to invert the comparison.
    let (negated, after_neg) = if let Some(stripped) = after_dot.strip_prefix("not_()") {
        let next = stripped.trim_start();
        if let Some(s2) = next.strip_prefix('.') {
            (true, s2)
        } else {
            return line.to_string();
        }
    } else {
        (false, after_dot)
    };
    // Find matcher name (alphanumeric/underscore until '(').
    let matcher_end = after_neg.find('(').unwrap_or(after_neg.len());
    if matcher_end == after_neg.len() {
        return line.to_string();
    }
    let matcher_raw = &after_neg[..matcher_end];
    // `to_not_<x>` is sugar for a negated `to_<x>` matcher (e.g. to_not_contain,
    // to_not_equal, to_not_be_nil) — equivalent to the `.not_().to_<x>()` form.
    let (negated, matcher_owned) = if let Some(rest) = matcher_raw.strip_prefix("to_not_") {
        (true, format!("to_{}", rest))
    } else {
        (negated, matcher_raw.to_string())
    };
    let matcher = matcher_owned.as_str();
    let matcher_args = &after_neg[matcher_end + 1..];
    // Strip the closing paren of the matcher call (best-effort: take up to last ')').
    let arg_str = match matcher_args.rfind(')') {
        Some(p) => matcher_args[..p].trim().to_string(),
        None => return line.to_string(),
    };

    // Parenthesize the equality subject only when it is a compound expression
    // (e.g. `if ready: 1 else: 0`, `a + b`). A bare atom — identifier, literal,
    // or a single call/member chain — must stay unparenthesized: the HIR BDD
    // recognizer matches `expect <a> == <b>` textually, and wrapping every
    // subject broke the plain `expect value == 1` form.
    fn equality_subject(actual: &str) -> String {
        if actual.chars().any(char::is_whitespace) {
            format!("({})", actual)
        } else {
            actual.to_string()
        }
    }

    let op_form = match matcher {
        "to_equal" | "to_be" => Some(if negated {
            format!("{} != {}", equality_subject(actual), arg_str)
        } else {
            format!("{} == {}", equality_subject(actual), arg_str)
        }),
        "to_be_nil" => Some(if negated {
            format!("{} != nil", actual)
        } else {
            format!("{} == nil", actual)
        }),
        "to_be_truthy" => Some(if negated {
            format!("not ({})", actual)
        } else {
            actual.to_string()
        }),
        "to_be_falsy" | "to_be_false" => Some(if negated {
            actual.to_string()
        } else {
            format!("not ({})", actual)
        }),
        "to_be_true" => Some(if negated {
            format!("not ({})", actual)
        } else {
            actual.to_string()
        }),
        "to_be_greater_than" => Some(if negated {
            format!("{} <= {}", actual, arg_str)
        } else {
            format!("{} > {}", actual, arg_str)
        }),
        "to_be_less_than" => Some(if negated {
            format!("{} >= {}", actual, arg_str)
        } else {
            format!("{} < {}", actual, arg_str)
        }),
        "to_be_at_least" => Some(if negated {
            format!("{} < {}", actual, arg_str)
        } else {
            format!("{} >= {}", actual, arg_str)
        }),
        "to_be_at_most" => Some(if negated {
            format!("{} > {}", actual, arg_str)
        } else {
            format!("{} <= {}", actual, arg_str)
        }),
        "to_contain" => Some(if negated {
            format!("not (({}).contains({}))", actual, arg_str)
        } else {
            format!("({}).contains({})", actual, arg_str)
        }),
        "to_start_with" => Some(if negated {
            format!("not (({}).starts_with({}))", actual, arg_str)
        } else {
            format!("({}).starts_with({})", actual, arg_str)
        }),
        "to_end_with" => Some(if negated {
            format!("not (({}).ends_with({}))", actual, arg_str)
        } else {
            format!("({}).ends_with({})", actual, arg_str)
        }),
        "to_have_length" => Some(if negated {
            format!("({}).len() != {}", actual, arg_str)
        } else {
            format!("({}).len() == {}", actual, arg_str)
        }),
        "to_be_empty" => Some(if negated {
            format!("({}).len() != 0", actual)
        } else {
            format!("({}).len() == 0", actual)
        }),
        _ => None,
    };
    match op_form {
        Some(form) => format!("{indent}expect {form}"),
        None => line.to_string(),
    }
}

/// Lightweight matcher-only preprocessor for interpreter mode.
///
/// Runs only the legacy infix matcher rewrite with NO class hoisting, NO
/// part-splitting, and NO `fn main()` wrapping. Method-form `std.spec`
/// assertions stay unchanged in interpreter mode because the interpreter
/// already supports them directly.
///
/// If no line changed the original path is returned unchanged (no temp file).
fn preprocess_matchers_only(path: &Path) -> Result<PathBuf, String> {
    let path_str = path.to_string_lossy();
    if !path_str.ends_with("_spec.spl") {
        return Ok(path.to_path_buf());
    }
    let content = fs::read_to_string(path).map_err(|e| format!("Failed to read {}: {}", path.display(), e))?;
    let mut changed = false;
    let mut out_lines: Vec<String> = Vec::with_capacity(content.lines().count());
    for raw_line in content.lines() {
        let infix = rewrite_infix_expect_line(raw_line);
        if infix != raw_line {
            changed = true;
        }
        out_lines.push(infix);
    }
    if !changed {
        return Ok(path.to_path_buf());
    }
    let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("spec.spl");
    let tmp_path = path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .join(format!(".spipe_matchers_{}", file_name));
    fs::write(&tmp_path, out_lines.join("\n")).map_err(|e| format!("Failed to write {}: {}", tmp_path.display(), e))?;
    Ok(tmp_path)
}

/// Net count of unclosed `[`/`(`/`{` on one line, skipping string literals
/// and `#` comments. Used so a multi-line top-level declaration such as
/// `val XS: [text] = [` ... `]` is kept whole at module scope: the closing
/// `]` sits at column 0 and is not itself a declaration keyword, so
/// indentation alone ended the declaration and swept the `]` into the
/// generated `fn main()`, leaving the module-scope list literal unterminated
/// ("parse: expected RBracket, found Val").
fn spipe_open_bracket_delta(line: &str) -> i64 {
    let mut delta = 0i64;
    let mut in_str: Option<char> = None;
    let mut escaped = false;
    for ch in line.chars() {
        if let Some(q) = in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_str = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_str = Some(ch),
            '#' => break,
            '[' | '(' | '{' => delta += 1,
            ']' | ')' | '}' => delta -= 1,
            _ => {}
        }
    }
    delta
}

fn preprocess_spipe_for_smf(path: &Path) -> Result<PathBuf, String> {
    let path_str = path.to_string_lossy();
    if !path_str.ends_with("_spec.spl") {
        return Ok(path.to_path_buf());
    }

    let content = fs::read_to_string(path).map_err(|e| format!("Failed to read {}: {}", path.display(), e))?;

    let mut import_parts = Vec::<String>::new();
    let mut top_level_parts = Vec::<String>::new();
    let mut body_parts = Vec::<String>::new();
    let mut in_docstring = false;
    let mut in_top_fn = false;
    let mut top_fn_indent = 0usize;
    let mut in_import_block = false;
    let mut import_brace_depth = 0usize;
    // Unclosed bracket depth of the top-level declaration being collected.
    let mut top_decl_depth = 0i64;

    // Hoisting state: when we encounter a nested `class`/`impl`/`enum`/`type`
    // at indent > 0 inside what would otherwise be body content, we lift the
    // entire definition (dedented to column 0) up to module scope. This
    // works around the HIR's rule that classes/enums/types cannot appear as
    // statements in a function body.
    let mut in_hoisted_def = false;
    let mut hoist_indent = 0usize;
    let mut hoisted_buf: Vec<String> = Vec::new();
    // Names already hoisted (to detect collisions between two specs that
    // define the same class name in different `it` blocks). On collision we
    // skip hoisting the second occurrence and emit a warning comment.
    let mut hoisted_names: std::collections::HashSet<String> = std::collections::HashSet::new();

    fn extract_def_name(trimmed: &str) -> Option<String> {
        // "class Foo", "class Foo<T>", "class Foo(", "enum Bar:" etc.
        // Also "impl Foo" / "impl Trait for Foo" — for impl we use the
        // whole signature as the key so two `impl Trait for Foo` don't
        // false-positive collide with two distinct `impl Foo` blocks; the
        // detector is best-effort.
        let rest = trimmed.split_once(' ').map(|(_, r)| r).unwrap_or(trimmed);
        let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
        if name.is_empty() {
            None
        } else {
            Some(name)
        }
    }
    fn is_hoistable_keyword(trimmed: &str) -> bool {
        trimmed.starts_with("class ")
            || trimmed.starts_with("impl ")
            || trimmed.starts_with("enum ")
            || trimmed.starts_with("type ")
    }

    let flush_hoisted = |buf: &mut Vec<String>, top: &mut Vec<String>, indent: usize| {
        if buf.is_empty() {
            return;
        }
        for raw in buf.drain(..) {
            if raw.trim().is_empty() {
                top.push(String::new());
                continue;
            }
            // Strip up to `indent` leading spaces so the hoisted block
            // sits at column 0 at module scope.
            let mut stripped = 0usize;
            let bytes = raw.as_bytes();
            while stripped < indent && stripped < bytes.len() && bytes[stripped] == b' ' {
                stripped += 1;
            }
            top.push(raw[stripped..].to_string());
        }
        top.push(String::new());
    };
    fn brace_balance_delta(line: &str) -> isize {
        let opens = line.chars().filter(|c| *c == '{').count() as isize;
        let closes = line.chars().filter(|c| *c == '}').count() as isize;
        opens - closes
    }

    for raw_line in content.lines() {
        // First, fold the `expect <a> <op> <b>` infix form (legacy specs use
        // `expect 1 + 1 == 2`) into the `expect(a).to_equal(b)` form so the
        // existing wrapper logic stays consistent. Then, immediately fold the
        // method-form `expect(a).to_equal(b)` BACK to `expect a == b` so the
        // HIR's BDD recognizer can lower it to a real `rt_bdd_expect_eq_rv`
        // call (R2-broader: matchers from `std.spec` are not linked in
        // compile mode, but the rt_bdd_expect_* builtins are).
        let infix_rewritten = rewrite_infix_expect_line(raw_line);
        let rewritten_line = rewrite_method_expect_line(&infix_rewritten);
        let line = rewritten_line.as_str();
        let trimmed = line.trim();

        if in_import_block {
            import_parts.push(line.to_string());
            import_brace_depth = import_brace_depth.saturating_add_signed(brace_balance_delta(line));
            if import_brace_depth == 0 {
                in_import_block = false;
            }
            continue;
        }

        if trimmed.starts_with("\"\"\"") {
            in_docstring = !in_docstring;
            if in_top_fn {
                top_level_parts.push(line.to_string());
            } else if in_hoisted_def {
                hoisted_buf.push(line.to_string());
            } else {
                body_parts.push(format!("    {}", line));
            }
            continue;
        }

        if in_docstring {
            if in_top_fn {
                top_level_parts.push(line.to_string());
            } else if in_hoisted_def {
                hoisted_buf.push(line.to_string());
            } else {
                body_parts.push(format!("    {}", line));
            }
            continue;
        }

        if trimmed.starts_with("import ") || trimmed.starts_with("use ") {
            import_parts.push(line.to_string());
            let brace_delta = brace_balance_delta(line);
            if brace_delta > 0 {
                in_import_block = true;
                import_brace_depth = brace_delta as usize;
            }
            continue;
        }

        // Check if this line starts a new top-level def at indent 0.
        // Includes fn/async fn/static fn AND class/impl/enum/trait/type/val/let/mod
        // so their (indented) bodies are preserved at module scope rather than
        // swept into `fn main()`.
        let line_indent = line.len().saturating_sub(trimmed.len());
        let starts_top_level = line_indent == 0
            && (trimmed.starts_with("fn ")
                || trimmed.starts_with("async fn ")
                || trimmed.starts_with("static fn ")
                || trimmed.starts_with("extern fn ")
                || trimmed.starts_with("class ")
                || trimmed.starts_with("impl ")
                || trimmed.starts_with("enum ")
                || trimmed.starts_with("trait ")
                || trimmed.starts_with("type ")
                || trimmed.starts_with("val ")
                || trimmed.starts_with("let ")
                || trimmed.starts_with("var ")
                || trimmed.starts_with("mod "));

        if in_top_fn {
            // A declaration whose first line left brackets open continues at
            // column 0 (the closing `]`), so indentation alone cannot end it.
            if top_decl_depth > 0 {
                top_decl_depth = (top_decl_depth + spipe_open_bracket_delta(line)).max(0);
                top_level_parts.push(line.to_string());
                continue;
            }
            if trimmed.is_empty() {
                top_level_parts.push(String::new());
                continue;
            }
            let current_indent = line.len().saturating_sub(trimmed.len());
            if current_indent > top_fn_indent {
                top_level_parts.push(line.to_string());
                continue;
            }
            in_top_fn = false;
            // Fall through so this line gets classified for itself.
        }

        // If we are currently accumulating a hoisted nested def, keep
        // consuming lines until indentation drops back to <= hoist_indent
        // (and is non-empty). Blank lines are kept inside the hoisted block.
        if in_hoisted_def {
            if trimmed.is_empty() {
                hoisted_buf.push(line.to_string());
                continue;
            }
            let cur = line.len().saturating_sub(trimmed.len());
            if cur > hoist_indent {
                hoisted_buf.push(line.to_string());
                continue;
            }
            // End of nested def — flush and fall through to classify the
            // current line normally.
            flush_hoisted(&mut hoisted_buf, &mut top_level_parts, hoist_indent);
            in_hoisted_def = false;
        }

        if starts_top_level {
            in_top_fn = true;
            top_fn_indent = 0;
            top_decl_depth = spipe_open_bracket_delta(line).max(0);
            top_level_parts.push(line.to_string());
            continue;
        }

        // Detect a nested hoistable definition: `class `/`impl `/`enum `/`type `
        // at indent > 0. If the name was already hoisted, leave the block
        // in the body (prefixed with a warning comment) — this will still
        // fail compile, but matches option (b) in the spec.
        if line_indent > 0 && is_hoistable_keyword(trimmed) {
            let name = extract_def_name(trimmed).unwrap_or_default();
            let key = format!("{}::{}", trimmed.split_whitespace().next().unwrap_or(""), name);
            if !name.is_empty() && hoisted_names.insert(key) {
                in_hoisted_def = true;
                hoist_indent = line_indent;
                hoisted_buf.clear();
                hoisted_buf.push(line.to_string());
                // Leave a placeholder comment in the body so the reader can
                // still see where the class was defined originally.
                body_parts.push(format!("    # (hoisted nested def `{}` to module scope)", trimmed));
                continue;
            } else {
                body_parts.push(format!(
                    "    # WARNING: duplicate nested def `{}` not hoisted (name collision)",
                    trimmed
                ));
                // Fall through and keep line in body as-is.
            }
        }

        if trimmed.is_empty() {
            body_parts.push(String::new());
        } else {
            body_parts.push(format!("    {}", line));
        }
    }

    // Flush any trailing hoisted block (file ends inside a nested def).
    if in_hoisted_def {
        flush_hoisted(&mut hoisted_buf, &mut top_level_parts, hoist_indent);
    }

    // R2-broader (2026-04-25): the SMF/native compile pipeline does NOT link
    // `std.spec` library symbols into the test binary. Specs that use the
    // method-form `expect(a).to_equal(b)` previously false-greened because
    // the matcher class was never linked. Strategy: rely entirely on the
    // HIR's built-in BDD recognizer (which lowers `describe`/`it`/`expect`
    // to real `rt_bdd_*` runtime functions linked in every binary) — the
    // method-form is rewritten to infix `expect a == b` per-line in the
    // loop above. Strip user `use std.spec` so it doesn't pull in the
    // unlinkable library; the compiler intercepts the names anyway.
    import_parts.retain(|line| {
        let t = line.trim_start();
        !(t.starts_with("use std.spec") || t.starts_with("import std.spec"))
    });

    // R2-broader Phase 2 (2026-04-26): only inline `SPIPE_INLINE_HELPERS`
    // when the spec actually calls one of those helpers. The helpers
    // contain bare `expect <expr>` references inside their `fn` bodies,
    // and the HIR BDD recognizer only intercepts `expect` patterns at the
    // top level of an `it` block — so unconditionally including the
    // helpers caused `Undefined symbol: expect (required by relocation N)`
    // SMF link failures for any spec that didn't otherwise need them.
    const SPIPE_HELPER_NAMES: &[&str] = &[
        "step",
        "pending",
        "skip",
        "skip_it",
        "check",
        "check_msg",
        "fail_assertion",
        "fail_test",
        "assert_eq",
        "assert_ne",
        "assert_true",
        "assert_false",
        "assert_nil",
        "assert_not_nil",
        "pending_on",
        "pending_skip",
        "expect",
    ];
    let body_joined = body_parts.join("\n");
    let top_joined = top_level_parts.join("\n");
    let helpers_used = SPIPE_HELPER_NAMES.iter().any(|name| {
        let needle = format!("{}(", name);
        body_joined.contains(&needle)
            || top_joined.contains(&needle)
            || (*name == "expect" && top_joined.contains("expect "))
    });
    let helpers_section = if helpers_used { SPIPE_INLINE_HELPERS } else { "" };

    let wrapped = format!(
        "{}\n{}\n{}\nfn main():\n{}",
        import_parts.join("\n"),
        helpers_section,
        top_joined,
        body_joined
    );
    let file_name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("wrapped_spec.spl");
    let tmp_path = path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .join(format!(".spipe_wrapped_entry_{}", file_name));
    fs::write(&tmp_path, wrapped).map_err(|e| format!("Failed to write {}: {}", tmp_path.display(), e))?;
    Ok(tmp_path)
}

fn existing_dependency_smf_path(dep_source: &Path) -> Option<PathBuf> {
    let _ = dep_source;
    None
}

/// Find the simple binary path.
///
/// Prefers the current executable so child subprocesses use the same binary
/// as the parent (ensuring consistent behavior and fixes).
fn find_simple_binary() -> PathBuf {
    // Honor an explicit override first so system/spec child processes can stay
    // on the same feature-bearing compiler binary the caller selected.
    if let Ok(env_bin) = std::env::var("SIMPLE_BINARY") {
        let path = PathBuf::from(env_bin);
        if path.exists() {
            return path;
        }
    }

    // Prefer the current executable — ensures child uses the same binary as parent
    if let Ok(exe) = std::env::current_exe() {
        if exe.exists() {
            return exe;
        }
    }

    // Fallback: try common locations, preferring local bin/simple and
    // platform-specific release layouts before the flat legacy path.
    let candidates = simple_binary_candidates();

    for candidate in candidates {
        if candidate.exists() {
            return candidate;
        }
    }

    PathBuf::from("./target/debug/simple")
}

fn simple_binary_candidates() -> Vec<PathBuf> {
    let mut candidates = repo_rust_binary_candidates();
    candidates.push(PathBuf::from("./bin/simple"));

    candidates.extend(platform_release_binary_candidates());
    candidates.push(PathBuf::from("./bin/wrappers/simple"));
    candidates.extend(local_rust_binary_candidates());
    candidates.push(PathBuf::from("simple"));
    candidates
}

fn repo_rust_binary_candidates() -> Vec<PathBuf> {
    if cfg!(target_os = "windows") {
        vec![
            PathBuf::from("./src/compiler_rust/target/release/simple.exe"),
            PathBuf::from("./src/compiler_rust/target/bootstrap/simple.exe"),
        ]
    } else {
        vec![
            PathBuf::from("./src/compiler_rust/target/release/simple"),
            PathBuf::from("./src/compiler_rust/target/bootstrap/simple"),
        ]
    }
}

fn local_rust_binary_candidates() -> Vec<PathBuf> {
    if cfg!(target_os = "windows") {
        vec![
            PathBuf::from("./target/bootstrap/simple.exe"),
            PathBuf::from("./target/release/simple.exe"),
            PathBuf::from("./target/debug/simple.exe"),
        ]
    } else {
        vec![
            PathBuf::from("./target/bootstrap/simple"),
            PathBuf::from("./target/release/simple"),
            PathBuf::from("./target/debug/simple"),
        ]
    }
}

fn platform_release_binary_candidates() -> Vec<PathBuf> {
    let mut candidates = Vec::new();

    if cfg!(target_os = "windows") {
        if cfg!(target_arch = "x86_64") {
            candidates.push(PathBuf::from("./bin/release/x86_64-pc-windows-msvc/simple.exe"));
            candidates.push(PathBuf::from("./bin/release/x86_64-pc-windows-gnu/simple.exe"));
        }
        if cfg!(target_arch = "aarch64") {
            candidates.push(PathBuf::from("./bin/release/aarch64-pc-windows-msvc/simple.exe"));
            candidates.push(PathBuf::from("./bin/release/aarch64-pc-windows-gnu/simple.exe"));
        }
    } else if cfg!(target_os = "macos") {
        if cfg!(target_arch = "aarch64") {
            candidates.push(PathBuf::from("./bin/release/aarch64-apple-darwin-macho/simple"));
            candidates.push(PathBuf::from("./bin/release/macos-arm64/simple"));
            candidates.push(PathBuf::from("./bin/release/darwin-aarch64/simple"));
        }
        if cfg!(target_arch = "x86_64") {
            candidates.push(PathBuf::from("./bin/release/macos-x86_64/simple"));
            candidates.push(PathBuf::from("./bin/release/darwin-x86_64/simple"));
        }
    } else if cfg!(target_os = "linux") {
        if cfg!(target_arch = "x86_64") {
            candidates.push(PathBuf::from("./bin/release/linux-x86_64/simple"));
            candidates.push(PathBuf::from("./bin/release/x86_64-unknown-linux-gnu/simple"));
        }
        if cfg!(target_arch = "aarch64") {
            candidates.push(PathBuf::from("./bin/release/linux-aarch64/simple"));
            candidates.push(PathBuf::from("./bin/release/aarch64-unknown-linux-gnu/simple"));
        }
    }

    candidates
}

/// Wait for a process with timeout.
///
/// Keeps `child` un-reaped on the calling thread until either stdout/stderr hit EOF
/// and the process exits, or `timeout` expires. Keeping `child` un-reaped guarantees
/// its PID remains pinned in the process table (eliminating PID-reuse races) and
/// ensures zombie-child + pipe-holding-descendant timeouts still reap the entire
/// process group on Linux, macOS, and FreeBSD.
fn wait_with_timeout(
    mut child: std::process::Child,
    timeout: Duration,
    own_process_group: bool,
) -> Result<(i32, String, String), String> {
    use std::io::Read;
    use std::sync::mpsc;
    use std::thread;

    let child_id = child.id();
    let deadline = Instant::now() + timeout;

    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();

    let (stdout_tx, stdout_rx) = mpsc::channel();
    let stdout_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut pipe) = stdout_pipe {
            let _ = pipe.read_to_end(&mut buf);
        }
        let _ = stdout_tx.send(buf);
    });

    let (stderr_tx, stderr_rx) = mpsc::channel();
    let stderr_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut pipe) = stderr_pipe {
            let _ = pipe.read_to_end(&mut buf);
        }
        let _ = stderr_tx.send(buf);
    });

    let kill_and_reap = |child: &mut std::process::Child| {
        // Timeout - kill the full process group (when caller spawned with
        // `process_group(0)`) so subprocess trees cannot survive a timed-out test.
        // Use libc::kill directly (never external `kill -TERM -<pid>`):
        // procps-ng 4.0.4 `/usr/bin/kill` parses `-1xxxx` without `--`
        // via getopt_long as optopt='1' and executes `kill(-1, SIGTERM)`,
        // terminating every process owned by the current UID.
        // `child` has not been reaped yet, so `child_id` cannot have been reused.
        #[cfg(unix)]
        {
            if own_process_group && child_id > 1 && child_id <= i32::MAX as u32 {
                let pid = child_id as libc::pid_t;
                unsafe {
                    if pid != libc::getpgrp() {
                        libc::kill(-pid, libc::SIGTERM);
                        libc::kill(-pid, libc::SIGKILL);
                    }
                }
            }
            let _ = child.kill();
        }

        #[cfg(windows)]
        {
            let _ = own_process_group;
            use std::process::Command as StdCommand;
            let _ = StdCommand::new("taskkill")
                .args(&["/F", "/T", "/PID", &child_id.to_string()])
                .status();
            let _ = child.kill();
        }

        let _ = child.wait();
    };

    let drain_readers_briefly = |h1: thread::JoinHandle<()>, h2: thread::JoinHandle<()>| {
        let wait_end = Instant::now() + Duration::from_millis(500);
        while (!h1.is_finished() || !h2.is_finished()) && Instant::now() < wait_end {
            thread::sleep(Duration::from_millis(10));
        }
        if h1.is_finished() {
            let _ = h1.join();
        }
        if h2.is_finished() {
            let _ = h2.join();
        }
    };

    let remaining = deadline.saturating_duration_since(Instant::now());
    let stdout_bytes = match stdout_rx.recv_timeout(remaining) {
        Ok(b) => b,
        Err(_) => {
            kill_and_reap(&mut child);
            drain_readers_briefly(stdout_handle, stderr_handle);
            return Err(format!("Test timed out after {} seconds", timeout.as_secs()));
        }
    };

    let remaining = deadline.saturating_duration_since(Instant::now());
    let stderr_bytes = match stderr_rx.recv_timeout(remaining) {
        Ok(b) => b,
        Err(_) => {
            kill_and_reap(&mut child);
            drain_readers_briefly(stdout_handle, stderr_handle);
            return Err(format!("Test timed out after {} seconds", timeout.as_secs()));
        }
    };

    let _ = stdout_handle.join();
    let _ = stderr_handle.join();

    // Both pipes closed; poll try_wait() until child exits or deadline expires
    // (handles children that close stdout/stderr early and then hang).
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let exit_code = status.code().unwrap_or(-1);
                let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
                let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();
                return Ok((exit_code, stdout, stderr));
            }
            Ok(None) => {
                if Instant::now() >= deadline {
                    kill_and_reap(&mut child);
                    return Err(format!("Test timed out after {} seconds", timeout.as_secs()));
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                return Err(format!("Process failed: {}", e));
            }
        }
    }
}

/// Run a single test file in SMF loader mode.
///
/// This is a real SMF path: preprocess spec files into an executable wrapper,
/// compile that source to a cached `.smf` artifact through the CLI, then
/// execute the resulting artifact directly.
pub fn run_test_file_smf_mode(path: &Path, cache: &BuildCache, options: &super::types::TestOptions) -> TestFileResult {
    let start = Instant::now();
    let source_path = match preprocess_spipe_for_smf(path) {
        Ok(path) => path,
        Err(err) => {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(err),
                individual_results: vec![],
            };
        }
    };

    let smf_path = match cache.smf_artifact_path(&source_path) {
        Ok(path) => path,
        Err(err) => {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(err),
                individual_results: vec![],
            };
        }
    };

    let dependency_sources = match collect_imported_module_paths(&source_path) {
        Ok(paths) => paths,
        Err(err) => {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(format!("Failed to resolve SMF dependencies: {}", err)),
                individual_results: vec![],
            };
        }
    };

    let compile_runner = create_test_runner(options);
    let compile_options = crate::CompileOptions::default();
    let mut dependency_artifacts = Vec::new();

    for dep_source in &dependency_sources {
        if let Some(existing_smf) = existing_dependency_smf_path(dep_source) {
            dependency_artifacts.push(existing_smf);
            continue;
        }
        let dep_smf = match cache.smf_artifact_path(dep_source) {
            Ok(path) => path,
            Err(err) => {
                return TestFileResult {
                    path: path.to_path_buf(),
                    passed: 0,
                    failed: 1,
                    skipped: 0,
                    ignored: 0,
                    duration_ms: start.elapsed().as_millis() as u64,
                    error: Some(err),
                    individual_results: vec![],
                };
            }
        };
        if cache.needs_rebuild(dep_source, "smf") {
            if let Err(err) = compile_runner.compile_file_to_smf_with_options(dep_source, &dep_smf, &compile_options) {
                return TestFileResult {
                    path: path.to_path_buf(),
                    passed: 0,
                    failed: 1,
                    skipped: 0,
                    ignored: 0,
                    duration_ms: start.elapsed().as_millis() as u64,
                    error: Some(format!(
                        "Failed to compile dependency {} to SMF: {}",
                        dep_source.display(),
                        err
                    )),
                    individual_results: vec![],
                };
            }
        }
        dependency_artifacts.push(dep_smf);
    }

    if cache.needs_rebuild(&source_path, "smf") {
        if let Err(err) = compile_runner.compile_file_to_smf_with_options(&source_path, &smf_path, &compile_options) {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(format!("Failed to compile {} to SMF: {}", source_path.display(), err)),
                individual_results: vec![],
            };
        }
    }

    rt_capture_stdout_start();
    rt_capture_stderr_start();
    rt_set_args_vec(&[]);
    // Clear in-process BDD state so any leftover counts from a previous test
    // don't pollute this file's snapshot below.
    rt_bdd_clear_state();

    let provider = default_runtime_provider();
    let registry = ModuleRegistry::new();
    let run_result: Result<i32, String> = (|| {
        for dep in &dependency_artifacts {
            registry
                .load_with_fallback(dep, |name| provider.get_symbol(name).map(|ptr| ptr as usize))
                .map_err(|e| format!("SMF dependency load failed ({}): {}", dep.display(), e))?;
        }
        let module = registry
            .load_with_fallback(&smf_path, |name| provider.get_symbol(name).map(|ptr| ptr as usize))
            .map_err(|e| format!("SMF load failed ({}): {}", smf_path.display(), e))?;
        run_main(&module)
    })();
    let bdd_snapshot = rt_bdd_snapshot_results();
    let captured_stdout = rt_capture_stdout_stop();
    let captured_stderr = rt_capture_stderr_stop();
    let wait_result: Result<(i32, String, String), String> =
        run_result.map(|exit_code| (exit_code, captured_stdout, captured_stderr));
    let duration_ms = start.elapsed().as_millis() as u64;

    match wait_result {
        Ok((exit_code, stdout, stderr)) => {
            let combined_output = format!("{}\n{}", stdout, stderr);
            let individual_results = parse_individual_results(&combined_output);
            let (passed, failed, skipped) = derive_counts_from_bdd_snapshot(
                &bdd_snapshot,
                &individual_results,
                &combined_output,
                exit_code,
                options,
            );

            let (failed, exit_error) = reconcile_child_exit_status(exit_code, passed, failed, &combined_output);
            let result = TestFileResult {
                path: path.to_path_buf(),
                passed,
                failed,
                skipped,
                ignored: 0,
                duration_ms,
                error: exit_error,
                individual_results,
            };
            let result = enforce_assert_ran(result, options, bdd_snapshot.len());
            emit_scenario_artifacts(path, &result);
            emit_test_artifacts(
                path,
                &result,
                ExecutionArtifacts {
                    stdout: Some(&stdout),
                    stderr: Some(&stderr),
                    combined: Some(&combined_output),
                    log_note: Some("Executed via SMF artifact"),
                },
            );
            result
        }
        Err(e) => {
            let result = TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms,
                error: Some(e),
                individual_results: vec![],
            };
            emit_scenario_artifacts(path, &result);
            emit_test_artifacts(path, &result, ExecutionArtifacts::none());
            result
        }
    }
}

/// Run a single test file in native binary mode.
///
/// Preprocesses `*_spec.spl` into a wrapped `fn main()` source, compiles to
/// a cached native ELF, and runs the ELF as a subprocess. `it` block bodies
/// actually execute (unlike interpreter-in-subprocess safe mode).
pub fn run_test_file_native_mode(
    path: &Path,
    cache: &BuildCache,
    options: &super::types::TestOptions,
) -> TestFileResult {
    let start = Instant::now();

    let source_path = match preprocess_spipe_for_smf(path) {
        Ok(p) => p,
        Err(err) => {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(err),
                individual_results: vec![],
            };
        }
    };

    let elf_path = match cache.compile_test_to_native(&source_path) {
        Ok(p) => p,
        Err(err) => {
            let duration_ms = start.elapsed().as_millis() as u64;
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms,
                error: Some(format!(
                    "Failed to compile {} to native ELF: {}",
                    source_path.display(),
                    err
                )),
                individual_results: vec![],
            };
        }
    };

    let mut cmd = Command::new(&elf_path);
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }

    let child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            return TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms: start.elapsed().as_millis() as u64,
                error: Some(format!("Failed to spawn native test ELF {}: {}", elf_path.display(), e)),
                individual_results: vec![],
            };
        }
    };

    let timeout_duration = Duration::from_secs(options.safe_mode_timeout);
    let wait_result = wait_with_timeout(child, timeout_duration, cfg!(unix));
    let duration_ms = start.elapsed().as_millis() as u64;

    match wait_result {
        Ok((exit_code, stdout, stderr)) => {
            let combined_output = format!("{}\n{}", stdout, stderr);
            let individual_results = parse_individual_results(&combined_output);
            let (passed, failed, skipped) = if !individual_results.is_empty() {
                let p = individual_results.iter().filter(|r| r.passed && !r.skipped).count();
                let f = individual_results.iter().filter(|r| !r.passed).count();
                let s = individual_results.iter().filter(|r| r.skipped).count();
                (p, f, s)
            } else {
                fallback_counts_from_output(&combined_output, exit_code, options)
            };

            let (failed, exit_error) = reconcile_child_exit_status(exit_code, passed, failed, &combined_output);
            let result = TestFileResult {
                path: path.to_path_buf(),
                passed,
                failed,
                skipped,
                ignored: 0,
                duration_ms,
                error: exit_error,
                individual_results,
            };
            let result = enforce_assert_ran(result, options, 0);
            emit_scenario_artifacts(path, &result);
            emit_test_artifacts(
                path,
                &result,
                ExecutionArtifacts {
                    stdout: Some(&stdout),
                    stderr: Some(&stderr),
                    combined: Some(&combined_output),
                    log_note: Some("Executed via native ELF"),
                },
            );
            result
        }
        Err(e) => {
            let result = TestFileResult {
                path: path.to_path_buf(),
                passed: 0,
                failed: 1,
                skipped: 0,
                ignored: 0,
                duration_ms,
                error: Some(e),
                individual_results: vec![],
            };
            emit_scenario_artifacts(path, &result);
            emit_test_artifacts(path, &result, ExecutionArtifacts::none());
            result
        }
    }
}

/// Create a Runner for test execution with appropriate GC settings.
fn create_test_runner(options: &super::types::TestOptions) -> Runner {
    if options.gc_off {
        Runner::new_no_gc()
    } else if options.gc_log {
        Runner::new_with_gc_logging()
    } else {
        Runner::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `# @timeout_secs <N>` directive parser must mirror the pure-Simple
    /// single-runner parser (`spec_timeout_secs_directive` in
    /// src/app/test_runner_new/test_runner_single.spl): first occurrence of the
    /// 16-byte key, run of ASCII decimal digits, 0 when absent or digitless.
    #[test]
    fn spec_timeout_secs_directive_parses_like_the_pure_simple_runner() {
        let dir = std::env::temp_dir().join(format!(
            "seed_timeout_directive_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).unwrap();

        let with_directive = dir.join("with_directive_spec.spl");
        std::fs::write(
            &with_directive,
            concat!(
                "# @timeout_secs 1500 (interpreted-mode suites are slow)\n",
                "use std.spec\n",
                "describe \"x\":\n",
                "    it \"y\":\n",
                "        expect(1).to_equal(1)\n",
            ),
        )
        .unwrap();
        assert_eq!(spec_timeout_secs_directive(&with_directive), 1500);

        // First occurrence wins, trailing digits after a separator are ignored,
        // and a digitless directive reads as absent — all exactly like the
        // pure-Simple parser.
        let multi = dir.join("multi_spec.spl");
        std::fs::write(
            &multi,
            "# @timeout_secs 90 extra\n# @timeout_secs 2400\n",
        )
        .unwrap();
        assert_eq!(spec_timeout_secs_directive(&multi), 90);

        let digitless = dir.join("digitless_spec.spl");
        std::fs::write(&digitless, "# @timeout_secs \n").unwrap();
        assert_eq!(spec_timeout_secs_directive(&digitless), 0);

        let absent = dir.join("absent_spec.spl");
        std::fs::write(&absent, "describe \"x\":\n").unwrap();
        assert_eq!(spec_timeout_secs_directive(&absent), 0);

        let missing = dir.join("does_not_exist_spec.spl");
        assert_eq!(spec_timeout_secs_directive(&missing), 0);
    }

    /// Regression: a multi-line top-level `val XS: [text] = [ ... ]` used to
    /// have its closing `]` (column 0, not a declaration keyword) swept into
    /// the generated `fn main()`, leaving the module-scope list literal
    /// unterminated and producing
    /// `parse: Unexpected token: expected RBracket, found Val`.
    /// Shape taken from test/perf/graphics_2d/no_duplication_spec.spl.
    #[test]
    fn spipe_wrapper_keeps_multiline_top_level_list_at_module_scope() {
        let dir = std::env::temp_dir().join(format!(
            "spipe_rbracket_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("multiline_list_spec.spl");
        std::fs::write(
            &src,
            concat!(
                "val CANONICAL_OUTPUT_DIRS: [text] = [\n",
                "    \"test/perf/graphics_2d/\",\n",
                "    \"test/perf/local_gpu_check/\"\n",
                "]\n",
                "\n",
                "val CANONICAL_BACKENDS: [text] = [\n",
                "    \"cpu\",\n",
                "    \"vulkan\"\n",
                "]\n",
                "\n",
                "describe \"multiline lists\":\n",
                "    it \"has two dirs\":\n",
                "        expect(CANONICAL_OUTPUT_DIRS.len()).to_equal(2)\n",
            ),
        )
        .unwrap();

        let out = preprocess_spipe_for_smf(&src).expect("preprocess must succeed");
        let wrapped = std::fs::read_to_string(&out).unwrap();
        let (top, body) = wrapped.split_once("fn main():").expect("wrapper must emit fn main()");

        // Both list literals must be closed *above* fn main().
        let opens = top.matches('[').count();
        let closes = top.matches(']').count();
        assert_eq!(opens, closes, "unbalanced brackets at module scope:\n{}", top);
        assert!(
            top.contains("val CANONICAL_BACKENDS"),
            "second declaration missing from module scope:\n{}",
            top
        );
        // The stray closing bracket must not have been indented into main().
        assert!(
            !body.lines().any(|l| l.trim() == "]"),
            "closing bracket leaked into fn main() body:\n{}",
            body
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn spipe_open_bracket_delta_ignores_strings_and_comments() {
        assert_eq!(spipe_open_bracket_delta("val xs = ["), 1);
        assert_eq!(spipe_open_bracket_delta("]"), -1);
        assert_eq!(spipe_open_bracket_delta("it \"matrix[0] is zero\":"), 0);
        assert_eq!(spipe_open_bracket_delta("val a = 1  # note [unclosed"), 0);
        assert_eq!(spipe_open_bracket_delta("fn f(a: i64) -> i64:"), 0);
    }
    use std::fs;
    use std::path::PathBuf;
    use std::sync::{Mutex, OnceLock};

    use tempfile::tempdir;

    fn cwd_lock() -> &'static Mutex<()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
    }

    struct CurrentDirGuard {
        previous: PathBuf,
    }

    impl Drop for CurrentDirGuard {
        fn drop(&mut self) {
            let _ = std::env::set_current_dir(&self.previous);
        }
    }

    fn with_temp_cwd() -> (tempfile::TempDir, CurrentDirGuard) {
        let tempdir = tempdir().expect("tempdir");
        let previous = std::env::current_dir().expect("current dir");
        std::env::set_current_dir(tempdir.path()).expect("set current dir");
        (tempdir, CurrentDirGuard { previous })
    }

    #[test]
    fn test_parse_test_output_basic() {
        let output = "5 examples, 2 failures";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 3);
        assert_eq!(failed, 2);
    }

    #[test]
    fn test_parse_test_output_all_pass() {
        let output = "10 examples, 0 failures";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 10);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_singular_example() {
        let output = "1 example, 0 failures";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 1);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_no_match() {
        let output = "random text";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 0);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_multiple_blocks() {
        // Multiple describe blocks each output "X examples, Y failures"
        let output = "3 examples, 0 failures\n4 examples, 1 failures\n3 examples, 0 failures";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 9); // 3 + 3 + 3
        assert_eq!(failed, 1);
    }

    #[test]
    fn test_parse_test_output_with_ansi_codes() {
        // Output with ANSI color codes (green for success)
        let output = "\x1b[32m2 examples, 0 failures\x1b[0m";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 2);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_summary_lines_are_authoritative() {
        let output = "\x1b[32mPassed: 28\x1b[0m\nFailed: 0\n\x1b[32m✓ All tests passed!\x1b[0m";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 28);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_with_ms_duration_suffix() {
        let output = "\x1b[32m2 examples, 0 failures\x1b[0m (12ms)";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 2);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_ignores_example_name_with_keywords() {
        // Regression for spec_verdict_forgeable_from_example_name_2026-08-17.md:
        // an example NAME mentioning "example" and "failure" must not be read
        // as a tally line (previously forged "33 total, 1 passed, 32 failed"
        // out of one genuinely passing example).
        let output = "  \x1b[32m✓ registers each example separately, not as one synthetic failure\x1b[0m\n1 example, 0 failures";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 1);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_ignores_summary_shaped_example_name() {
        // False-GREEN direction of the same defect: a passing example named
        // like a tally must not inflate the pass count when no Passed:/Failed:
        // summary lines exist.
        let output = "  \x1b[32m✓ 99 examples, 0 failures\x1b[0m";
        let (passed, failed) = parse_test_output(output);
        assert_eq!(passed, 0);
        assert_eq!(failed, 0);
    }

    #[test]
    fn test_parse_test_output_rejects_partial_tally_shapes() {
        for output in [
            "examples, 2 failures",
            "5 examples, failures",
            "5 examples, 2 failures plus extra words",
            " Passed: 3 trailing",
        ] {
            let (passed, failed) = parse_test_output(output);
            assert_eq!(passed, 0, "input: {output:?}");
            assert_eq!(failed, 0, "input: {output:?}");
        }
    }

    #[test]
    fn test_pass_then_nonzero_exit_is_reconciled_to_failure() {
        // Regression for doc/08_tracking/bug/test_runner_trusts_verdict_over_nonzero_exit_ignoring_outcome_2026-09-01.md:
        // a spec whose assertions all reported passing must NOT be reported
        // green if the child process then exited non-zero (crash/abort/exit(N)).
        let output = "[INFO] JIT compilation failed, falling back to interpreter: nope\n1 example, 0 failures";
        let (passed, failed) = parse_test_output(output);
        let (failed, error) = reconcile_child_exit_status(1, passed, failed, output);
        assert_eq!(failed, 1);
        assert!(error.is_some());
    }

    #[test]
    fn test_zero_exit_with_clean_summary_is_untouched() {
        // Negative control: a normal zero-exit pass must not be reclassified.
        let output = "1 example, 0 failures";
        let (passed, failed) = parse_test_output(output);
        let (failed, error) = reconcile_child_exit_status(0, passed, failed, output);
        assert_eq!(failed, 0);
        assert_eq!(error, None);
    }

    #[test]
    fn test_nonzero_exit_without_bdd_summary_still_errors() {
        let output = "random text";
        let (passed, failed) = parse_test_output(output);
        let (failed, error) = reconcile_child_exit_status(1, passed, failed, output);
        assert_eq!(failed, 0);
        assert_eq!(error, Some("Process exited with code 1".to_string()));
    }

    #[test]
    fn test_already_failed_nonzero_exit_keeps_failed_count_and_no_extra_error() {
        // A file that already parsed a real failure doesn't need the exit
        // code to add a second, redundant diagnostic.
        let output = "2 examples, 1 failure";
        let (passed, failed) = parse_test_output(output);
        let (new_failed, error) = reconcile_child_exit_status(1, passed, failed, output);
        assert_eq!(new_failed, failed);
        assert_eq!(error, None);
    }

    #[test]
    fn test_nonzero_exit_with_clean_ok_verdict_is_forgiven() {
        // The one documented legitimate non-zero-exit shape: `describe(...)`
        // as the tail expression of `fn main()` makes its return value (an
        // example count, not a status) the process exit code. The driver's
        // own SPEC FILE VERDICT line, with outcome=OK and dropped=0, is
        // positive evidence the module ran cleanly and nothing failed.
        let output = "z\n  \u{2713} passes\n\n1 example, 0 failures\n\
                       SPEC FILE VERDICT: /tmp/tail_expr_spec.spl outcome=OK declared>=0 executed=1 passed=1 failed=0 skipped=0 dropped=0";
        let (passed, failed) = parse_test_output(output);
        let (failed, error) = reconcile_child_exit_status(1, passed, failed, output);
        assert_eq!(failed, 0);
        assert_eq!(error, None);
    }

    #[test]
    fn test_nonzero_exit_with_error_outcome_verdict_still_fails() {
        // Regression for the outcome-blind version of this gate: a verdict
        // line with a clean count but outcome=ERROR (a runtime error in
        // fn main() AFTER the BDD table was tallied) must NOT be forgiven.
        let output = "x\n  \u{2713} passes\n\n1 example, 0 failures\n\
                       SPEC FILE VERDICT: /tmp/pass_then_die_spec.spl outcome=ERROR declared>=1 executed=1 passed=1 failed=0 skipped=0 dropped=0";
        let (passed, failed) = parse_test_output(output);
        let (failed, error) = reconcile_child_exit_status(1, passed, failed, output);
        assert_eq!(failed, 1);
        assert!(error.is_some());
    }

    #[test]
    fn test_parse_individual_results_ignores_success_banner() {
        let output = "\x1b[32m✓ All tests passed!\x1b[0m";
        let results = parse_individual_results(output);
        assert!(results.is_empty());
    }

    /// The measured drop shape: five unconditionally-declared examples, a bare
    /// `return` opening the second `describe` body.
    const DROPPING_SPEC_SOURCE: &str = "describe \"alpha\":\n    it \"a1\":\n        expect(1).to_equal(1)\n    it \"a2\":\n        expect(2).to_equal(2)\n\ndescribe \"beta\":\n    return\n    it \"b1\":\n        expect(3).to_equal(3)\n    it \"b2\":\n        expect(4).to_equal(4)\n\ndescribe \"gamma\":\n    it \"g1\":\n        expect(5).to_equal(5)\n";

    fn drop_fixture(tag: &str, source: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("simple_testdrop_{}_{}.spl", tag, std::process::id()));
        std::fs::write(&path, source).expect("write fixture");
        path
    }

    fn executed_results(n: usize, skipped: bool) -> Vec<IndividualTestResult> {
        (0..n)
            .map(|i| IndividualTestResult {
                name: format!("e{}", i),
                group: "g".to_string(),
                passed: true,
                skipped,
            })
            .collect()
    }

    fn green_result(path: PathBuf, individual_results: Vec<IndividualTestResult>) -> TestFileResult {
        let passed = individual_results.len();
        TestFileResult {
            path,
            passed,
            failed: 0,
            skipped: 0,
            ignored: 0,
            duration_ms: 0,
            error: None,
            individual_results,
        }
    }

    /// The case that previously landed in `Results:` as a pass.
    #[test]
    fn dropped_examples_fail_the_file_on_the_test_path() {
        let path = drop_fixture("dropped", DROPPING_SPEC_SOURCE);
        let result = enforce_no_dropped_examples(green_result(path.clone(), executed_results(3, false)));
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.failed, 1);
        assert_eq!(result.passed, 0);
        let msg = result.error.as_deref().unwrap_or("");
        assert!(msg.contains("DROPPED: 2 of 5"), "unexpected message: {msg}");
    }

    /// The inverse: a complete run of the same file stays green.
    #[test]
    fn a_complete_run_stays_green_on_the_test_path() {
        let path = drop_fixture("complete", DROPPING_SPEC_SOURCE);
        let result = enforce_no_dropped_examples(green_result(path.clone(), executed_results(5, false)));
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.failed, 0);
        assert_eq!(result.passed, 5);
        assert!(result.error.is_none());
    }

    /// Skipped examples are recorded, so they are executed, not dropped.
    #[test]
    fn skipped_examples_are_not_dropped_on_the_test_path() {
        let path = drop_fixture("skipped", DROPPING_SPEC_SOURCE);
        let result = enforce_no_dropped_examples(green_result(path.clone(), executed_results(5, true)));
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.failed, 0);
        assert!(result.error.is_none());
    }

    /// Runtime-expanded examples can legitimately exceed the floor.
    #[test]
    fn executing_more_than_the_floor_stays_green_on_the_test_path() {
        let path = drop_fixture("expanded", DROPPING_SPEC_SOURCE);
        let result = enforce_no_dropped_examples(green_result(path.clone(), executed_results(12, false)));
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.failed, 0);
        assert!(result.error.is_none());
    }

    /// Recording zero examples is the `--assert-ran` guard's job, not this one:
    /// many non-BDD execution modes legitimately record nothing.
    #[test]
    fn zero_recorded_examples_is_left_to_the_assert_ran_guard() {
        let path = drop_fixture("empty", DROPPING_SPEC_SOURCE);
        let result = enforce_no_dropped_examples(green_result(path.clone(), vec![]));
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.failed, 0);
        assert!(result.error.is_none());
    }

    /// An existing failure keeps its own diagnosis.
    #[test]
    fn an_existing_failure_is_not_relabelled_as_a_drop() {
        let path = drop_fixture("prefail", DROPPING_SPEC_SOURCE);
        let mut result = green_result(path.clone(), executed_results(3, false));
        result.failed = 1;
        result.error = Some("original diagnosis".to_string());

        let result = enforce_no_dropped_examples(result);
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.error.as_deref(), Some("original diagnosis"));
    }

    /// A non-spec file has a floor of zero and is never touched.
    #[test]
    fn a_non_spec_file_is_never_reported_as_dropping() {
        let path = drop_fixture("plain", "fn main() -> i64:\n    return 0\n");
        let result = enforce_no_dropped_examples(green_result(path.clone(), executed_results(1, false)));
        let _ = std::fs::remove_file(&path);

        assert_eq!(result.failed, 0);
        assert!(result.error.is_none());
    }

    /// A file we cannot read yields no measurement, and no invented drop.
    #[test]
    fn an_unmeasurable_file_never_invents_a_drop_on_the_test_path() {
        let missing = std::env::temp_dir().join("simple_testdrop_definitely_absent.spl");
        let _ = std::fs::remove_file(&missing);

        assert_eq!(declared_example_floor(&missing), None);
        let result = enforce_no_dropped_examples(green_result(missing, executed_results(1, false)));
        assert_eq!(result.failed, 0);
        assert!(result.error.is_none());
    }

    #[test]
    fn test_assert_ran_rejects_synthetic_success() {
        let options = super::super::types::TestOptions {
            assert_ran: true,
            ..Default::default()
        };
        let result = TestFileResult {
            path: PathBuf::from("test/feature/scilib/false_green_spec.spl"),
            passed: 1,
            failed: 0,
            skipped: 0,
            ignored: 0,
            duration_ms: 0,
            error: None,
            individual_results: vec![],
        };

        let result = enforce_assert_ran(result, &options, 0);

        assert_eq!(result.passed, 0);
        assert_eq!(result.failed, 1);
        assert!(result.error.as_deref().unwrap_or("").contains("--assert-ran"));
    }

    #[test]
    fn test_assert_ran_accepts_bdd_snapshot() {
        let options = super::super::types::TestOptions {
            assert_ran: true,
            ..Default::default()
        };
        let result = TestFileResult {
            path: PathBuf::from("test/feature/scilib/real_spec.spl"),
            passed: 1,
            failed: 0,
            skipped: 0,
            ignored: 0,
            duration_ms: 0,
            error: None,
            individual_results: vec![],
        };

        let result = enforce_assert_ran(result, &options, 1);

        assert_eq!(result.passed, 1);
        assert_eq!(result.failed, 0);
        assert!(result.error.is_none());
    }

    #[test]
    fn test_strip_ansi_codes() {
        assert_eq!(strip_ansi_codes("\x1b[32mhello\x1b[0m"), "hello");
        assert_eq!(strip_ansi_codes("no codes"), "no codes");
        assert_eq!(strip_ansi_codes("\x1b[1;31mred\x1b[0m"), "red");
    }

    #[test]
    fn test_build_safe_mode_child_args_runs_spec_directly() {
        let options = super::super::types::TestOptions::default();
        // `preprocess_matchers_only` only writes a `.spipe_matchers_` sibling when
        // a line actually changes, so the spec must exist and carry an infix
        // matcher. The old fixture pointed at a nonexistent `test/example_spec.spl`,
        // so the read failed and the call silently fell back to the original path.
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("example_spec.spl");
        fs::write(
            &spec_path,
            "describe \"safe\":\n    it \"runs\":\n        expect value to_equal 1\n",
        )
        .expect("write spec");

        let args = build_safe_mode_child_args(&spec_path, &options);

        assert_eq!(args.first().map(String::as_str), Some("run"));
        assert_eq!(
            args.get(1).map(String::as_str),
            tempdir.path().join(".spipe_matchers_example_spec.spl").to_str()
        );
        assert!(!args.iter().any(|arg| arg == "test"));
    }

    #[test]
    fn test_build_safe_mode_child_args_forwards_composite_mode() {
        let options = super::super::types::TestOptions {
            execution_mode: TestExecutionMode::Composite("interpreter(remote(baremetal(riscv32)))".to_string()),
            ..Default::default()
        };

        let args = build_safe_mode_child_args(Path::new("test/example_spec.spl"), &options);

        assert!(args
            .iter()
            .any(|arg| arg == "--mode=interpreter(remote(baremetal(riscv32)))"));
    }

    #[test]
    fn test_build_safe_mode_child_args_forwards_target() {
        let options = super::super::types::TestOptions {
            target: Some(simple_common::target::Target::parse("x86_64-simpleos").expect("target")),
            ..Default::default()
        };

        let args = build_safe_mode_child_args(Path::new("test/example_spec.spl"), &options);

        assert!(args.iter().any(|arg| arg == "--target=x86_64-simpleos"));
    }

    #[test]
    fn test_build_safe_mode_child_args_forwards_cache_flags() {
        let options = super::super::types::TestOptions {
            no_cache: true,
            no_db: true,
            ..Default::default()
        };

        let args = build_safe_mode_child_args(Path::new("test/example_spec.spl"), &options);

        assert!(args.iter().any(|arg| arg == "--no-cache"));
        assert!(args.iter().any(|arg| arg == "--no-db"));
    }

    #[test]
    fn test_write_artifact_bundle_writes_summary_and_output_log() {
        let _guard = cwd_lock().lock().expect("lock cwd");
        let (_tempdir, _cwd_guard) = with_temp_cwd();

        let spec_path = Path::new("test/unit/app/tooling/test_runner_simple_spec.spl");
        write_artifact_bundle(spec_path, 3, 1, 2, 0, 42, Some("boom"), Some("combined runner output"));

        let artifact_dir = artifact_dir_for_test(spec_path);
        let summary = fs::read_to_string(artifact_dir.join("summary.txt")).expect("summary");
        let output = fs::read_to_string(artifact_dir.join("output.log")).expect("output");

        assert!(summary.contains("spec: test/unit/app/tooling/test_runner_simple_spec.spl"));
        assert!(summary.contains("passed: 3"));
        assert!(summary.contains("failed: 1"));
        assert!(summary.contains("skipped: 2"));
        assert!(summary.contains("duration_ms: 42"));
        assert!(summary.contains("error: boom"));
        assert!(summary.contains("Individual Results:"));
        assert_eq!(output, "combined runner output");
    }

    #[test]
    fn test_preprocess_spipe_hoists_top_level_externs_out_of_main() {
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("extern_hoist_spec.spl");
        fs::write(
            &spec_path,
            r#"use std.spipe.*

extern fn rt_file_read_text(path: text) -> text

describe "extern hoist":
    it "keeps externs at module scope":
        expect(true).to_equal(true)
"#,
        )
        .expect("write spec");

        let wrapped = preprocess_spipe_for_smf(&spec_path).expect("preprocess");
        let wrapped_source = fs::read_to_string(wrapped).expect("read wrapped");

        let main_idx = wrapped_source.find("fn main():").expect("main");
        let extern_idx = wrapped_source
            .find("extern fn rt_file_read_text(path: text) -> text")
            .expect("extern");
        assert!(extern_idx < main_idx, "extern should stay above fn main()");
        assert!(!wrapped_source.contains("fn expect<T>(actual: T) -> Expectation<T>:"));
    }

    #[test]
    fn test_preprocess_spipe_rewrites_infix_expect_matchers() {
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("infix_expect_spec.spl");
        fs::write(
            &spec_path,
            r#"use std.spipe.*

describe "infix":
    it "rewrites":
        expect value to_equal 1
        expect output to_contain "ok"
"#,
        )
        .expect("write spec");

        let wrapped = preprocess_spipe_for_smf(&spec_path).expect("preprocess");
        let wrapped_source = fs::read_to_string(wrapped).expect("read wrapped");

        assert!(wrapped_source.contains("expect value == 1"));
        assert!(wrapped_source.contains("expect (output).contains(\"ok\")"));
    }

    #[test]
    fn test_preprocess_spipe_inlines_expect_for_expect_only_helper() {
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("expect_only_helper_spec.spl");
        fs::write(
            &spec_path,
            r#"use std.spec.*

fn helper():
    expect(false).to_equal(true)

describe "expect helper":
    it "fails through the real matcher":
        helper()
"#,
        )
        .expect("write spec");

        let wrapped = preprocess_spipe_for_smf(&spec_path).expect("preprocess");
        let wrapped_source = fs::read_to_string(wrapped).expect("read wrapped");

        assert!(wrapped_source.contains("fn expect(value):"));
        assert!(wrapped_source.contains("rt_bdd_expect_truthy(value)"));
        assert!(wrapped_source.contains("expect false == true"));
        assert!(!wrapped_source.contains(".to_equal("));
        assert!(!wrapped_source.contains("use std.spec"));
    }

    #[test]
    fn test_preprocess_spipe_parenthesizes_conditional_equality_subject() {
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("conditional_expect_spec.spl");
        fs::write(
            &spec_path,
            r#"use std.spec.*

describe "conditional":
    it "rewrites":
        expect(if ready: 1 else: 0).to_equal(1)
"#,
        )
        .expect("write spec");

        let wrapped = preprocess_spipe_for_smf(&spec_path).expect("preprocess");
        let wrapped_source = fs::read_to_string(wrapped).expect("read wrapped");

        assert!(wrapped_source.contains("expect (if ready: 1 else: 0) == 1"));
    }

    #[test]
    fn preprocess_matchers_only_keeps_method_form_for_interpreter_mode() {
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("method_expect_spec.spl");
        fs::write(
            &spec_path,
            r#"use std.spec.*

describe "method form":
    it "stays intact":
        expect(scheduler.green_current_task_on_cpu(0u32)).to_equal(404)
"#,
        )
        .expect("write spec");

        let processed = preprocess_matchers_only(&spec_path).expect("preprocess");
        let processed_source = fs::read_to_string(processed).expect("read processed");

        assert!(processed_source.contains("expect(scheduler.green_current_task_on_cpu(0u32)).to_equal(404)"));
        assert!(!processed_source.contains("expect scheduler.green_current_task_on_cpu(0u32) == 404"));
    }

    #[test]
    fn test_preprocess_spipe_keeps_multiline_braced_imports_above_main() {
        let tempdir = tempdir().expect("tempdir");
        let spec_path = tempdir.path().join("multiline_import_spec.spl");
        fs::write(
            &spec_path,
            r#"use std.db.accel.{
    RowBitmap,
    build_bitmap_eq_u32_predicate
}

fn build_boundary_scan_values() -> Array<u32>:
    [0u32, 1u32]

describe "bitmap":
    it "wraps":
        expect true == true
"#,
        )
        .expect("write spec");

        let wrapped = preprocess_spipe_for_smf(&spec_path).expect("preprocess");
        let wrapped_source = fs::read_to_string(wrapped).expect("read wrapped");

        let import_idx = wrapped_source.find("use std.db.accel.{").expect("import start");
        let import_end_idx = wrapped_source
            .find("}\n\nfn build_boundary_scan_values()")
            .expect("import end before helper fn");
        let helper_idx = wrapped_source
            .find("fn build_boundary_scan_values() -> Array<u32>:")
            .expect("helper fn");
        let main_idx = wrapped_source.find("fn main():").expect("main");

        assert!(import_idx < import_end_idx, "import block should be preserved");
        assert!(
            import_end_idx < helper_idx,
            "helper fn should follow the full import block"
        );
        assert!(helper_idx < main_idx, "top-level helper fn should stay above fn main()");
        assert!(
            wrapped_source.contains("    RowBitmap,\n    build_bitmap_eq_u32_predicate\n}"),
            "multiline import members should remain inside the braced import block"
        );
    }

    #[cfg(unix)]
    struct TestProcessCleanup {
        pgid: Option<libc::pid_t>,
        pids: Vec<libc::pid_t>,
    }

    #[cfg(unix)]
    impl Drop for TestProcessCleanup {
        fn drop(&mut self) {
            unsafe {
                if let Some(pgid) = self.pgid {
                    if pgid > 1 && pgid != libc::getpgrp() {
                        libc::kill(-pgid, libc::SIGKILL);
                    }
                }
                for &pid in &self.pids {
                    if pid > 1 {
                        libc::kill(pid, libc::SIGKILL);
                    }
                }
            }
        }
    }

    #[cfg(unix)]
    fn pid_is_live_non_zombie(pid: libc::pid_t) -> bool {
        if unsafe { libc::kill(pid, 0) } != 0 {
            return false;
        }
        #[cfg(target_os = "linux")]
        if let Ok(stat) = fs::read_to_string(format!("/proc/{}/stat", pid)) {
            if let Some(after_comm) = stat.rfind(") ") {
                if stat[after_comm + 2..].starts_with('Z') {
                    return false;
                }
            }
        }
        true
    }

    #[cfg(unix)]
    #[test]
    fn wait_with_timeout_kills_child_process_group_without_external_kill() {
        use std::os::unix::process::CommandExt;

        let tempdir = tempdir().expect("tempdir");
        let pid_file = tempdir.path().join("grandchild.pid");

        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c")
            .arg("sleep 30 & printf '%s\\n' \"$!\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; wait")
            .arg("_")
            .arg(&pid_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        cmd.process_group(0);

        let child = cmd.spawn().expect("spawn sh");
        let child_pid = child.id() as libc::pid_t;
        let mut cleanup = TestProcessCleanup {
            pgid: Some(child_pid),
            pids: vec![child_pid],
        };

        // Poll until atomic rename delivers a parseable grandchild PID.
        let deadline = Instant::now() + Duration::from_secs(2);
        let grandchild_pid: libc::pid_t = loop {
            if let Ok(contents) = fs::read_to_string(&pid_file) {
                if let Ok(parsed) = contents.trim().parse::<libc::pid_t>() {
                    break parsed;
                }
            }
            assert!(Instant::now() < deadline, "timed out waiting for grandchild pid file");
            std::thread::sleep(Duration::from_millis(20));
        };
        cleanup.pids.push(grandchild_pid);

        let res = wait_with_timeout(child, Duration::from_millis(150), true);
        assert!(res.is_err(), "expected timeout error");
        assert!(res.unwrap_err().contains("timed out"));

        // Verify both child and grandchild are gone (or zombie in containers) within 1s.
        let reap_deadline = Instant::now() + Duration::from_secs(1);
        while Instant::now() < reap_deadline
            && (pid_is_live_non_zombie(child_pid) || pid_is_live_non_zombie(grandchild_pid))
        {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(
            !pid_is_live_non_zombie(grandchild_pid),
            "grandchild should be killed"
        );
    }

    #[cfg(unix)]
    #[test]
    fn wait_with_timeout_kills_pipe_holding_grandchild_after_child_exits() {
        use std::os::unix::process::CommandExt;

        let tempdir = tempdir().expect("tempdir");
        let pid_file = tempdir.path().join("orphan.pid");

        // Child exits immediately into zombie state while grandchild keeps stdout open.
        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c")
            .arg("sleep 30 & printf '%s\\n' \"$!\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; exit 0")
            .arg("_")
            .arg(&pid_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        cmd.process_group(0);

        let child = cmd.spawn().expect("spawn sh");
        let child_pid = child.id() as libc::pid_t;
        let mut cleanup = TestProcessCleanup {
            pgid: Some(child_pid),
            pids: vec![child_pid],
        };

        let deadline = Instant::now() + Duration::from_secs(2);
        let grandchild_pid: libc::pid_t = loop {
            if let Ok(contents) = fs::read_to_string(&pid_file) {
                if let Ok(parsed) = contents.trim().parse::<libc::pid_t>() {
                    break parsed;
                }
            }
            assert!(Instant::now() < deadline, "timed out waiting for orphan pid file");
            std::thread::sleep(Duration::from_millis(20));
        };
        cleanup.pids.push(grandchild_pid);

        let res = wait_with_timeout(child, Duration::from_millis(150), true);
        assert!(res.is_err(), "expected timeout error when grandchild holds pipe open");

        let reap_deadline = Instant::now() + Duration::from_secs(1);
        while Instant::now() < reap_deadline && pid_is_live_non_zombie(grandchild_pid) {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(
            !pid_is_live_non_zombie(grandchild_pid),
            "pipe-holding grandchild should be killed even when parent exited to zombie"
        );
    }

    #[cfg(unix)]
    #[test]
    fn wait_with_timeout_does_not_kill_shared_process_group() {
        // Spawn child WITHOUT process_group(0), so it shares our PGID.
        // Passing own_process_group=false must kill only the child PID, never our own PGID.
        let mut cmd = Command::new("/bin/sleep");
        cmd.arg("30").stdout(Stdio::piped()).stderr(Stdio::piped());
        let child = cmd.spawn().expect("spawn sleep");
        let child_pid = child.id() as libc::pid_t;
        let _cleanup = TestProcessCleanup {
            pgid: None,
            pids: vec![child_pid],
        };

        let res = wait_with_timeout(child, Duration::from_millis(150), false);
        assert!(res.is_err(), "expected timeout error");
        let reap_deadline = Instant::now() + Duration::from_secs(1);
        while Instant::now() < reap_deadline && pid_is_live_non_zombie(child_pid) {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(!pid_is_live_non_zombie(child_pid), "child sleep should be killed");
    }
}
