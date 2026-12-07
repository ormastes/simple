//! Tests for line coverage in the interpreter

use simple_compiler::{interpreter, coverage};
use simple_parser::Parser;

/// Helper to run Simple code through the interpreter
fn run_interpreter(code: &str) -> Result<i32, Box<dyn std::error::Error>> {
    let mut parser = Parser::new(code);
    let module = parser.parse()?;
    Ok(interpreter::evaluate_module(&module.items)?)
}

/// Helper to enable and check coverage
fn check_coverage_enabled() -> bool {
    coverage::is_coverage_enabled()
}

/// Helper to get the global coverage collector
fn get_coverage() -> Option<&'static std::sync::Mutex<coverage::CoverageCollector>> {
    coverage::get_global_coverage()
}

#[test]
fn test_interpreter_todo_is_noop() {
    let code = r#"todo("implement retry backoff", "tracked by SIMPLE-123")
main = 7"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 7);
}

#[test]
fn test_interpreter_unsafe_block_tail_and_loop_control() {
    let code = r#"fn danger_tail() -> i32:
    danger:
        val x = 40
        x + 2

fn danger_continue() -> i32:
    var total = 0
    for i in 0..5:
        danger:
            if i == 2:
                continue
            total = total + i
    return total

main = danger_tail() + danger_continue()"#;

    assert_eq!(run_interpreter(code).unwrap(), 50);
}

// Bug #172: stacked block-form `defer:` bodies must unwind in LIFO order
// (last registered, first executed) — same contract as stacked statement-form
// `defer expr`. Both forms share the tail-injection mechanism in
// `macro::state::{queue_tail_injection, exit_block_scope}`; a module-global
// mutated by each defer body, order-sensitive via `G = G * 10 + N`, detects
// both a wrong-order (FIFO) regression and a double-execution regression in
// one assertion: LIFO -> 21, FIFO -> 12, double-exec (any order) -> 3+ digits.
//
// `G` is read back through a function (`read_g()`), not directly at module
// top level: top-level `Node::Let` syncs `var`/`val` into the interpreter's
// `MODULE_GLOBALS` side-table (for function-body access) only once, at
// declaration time — a *direct* top-level read after a function mutates `G`
// would observe the stale pre-call value from the module's own `Env`, not
// `MODULE_GLOBALS`. Routing the read through a function avoids that unrelated
// staleness quirk and keeps this test focused on defer ordering.
//
// No explicit `main()` call is used — `evaluate_module` drives `helper()`
// exactly once via the top-level statement below, avoiding an unrelated
// driver-level auto-invoke-main artifact that would double the WHOLE
// program (not defer-specific) if `main()` were also called explicitly.
#[test]
fn test_interpreter_stacked_block_form_defer_runs_lifo() {
    let code = r#"var G: i32 = 0

fn helper():
    defer:
        G = G * 10 + 1
    defer:
        G = G * 10 + 2

fn read_g() -> i32:
    return G

helper()
main = read_g()"#;

    assert_eq!(run_interpreter(code).unwrap(), 21);
}

// Control comparison: statement-form `defer expr` shares the same
// tail-injection mechanism, so it must show the identical LIFO contract.
#[test]
fn test_interpreter_stacked_statement_form_defer_runs_lifo() {
    let code = r#"var G: i32 = 0

fn helper():
    defer G = G * 10 + 1
    defer G = G * 10 + 2

fn read_g() -> i32:
    return G

helper()
main = read_g()"#;

    assert_eq!(run_interpreter(code).unwrap(), 21);
}

#[test]
fn test_interpreter_method_call_preserves_bitfield_static_new() {
    let code = r#"bitfield Flags(u32):
    a: 4
    b: 28

var flags: Flags = Flags.new(3)
main = flags.a"#;

    assert_eq!(run_interpreter(code).unwrap(), 3);
}

#[test]
fn test_nested_block_var_redeclaration_restores_outer_binding() {
    let code = r#"fn probe() -> i32:
    var kpath = 40
    for item in [1]:
        if item == 1:
            var kpath = 2
            kpath = kpath + 1
    return kpath

main = probe()"#;

    assert_eq!(run_interpreter(code).unwrap(), 40);
}

#[test]
fn test_line_coverage_basic() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"val x = 10
val y = 20
main = x + y"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 30);

    if let Some(cov) = get_coverage() {
        if let Ok(cov) = cov.lock() {
            let stats = cov.stats();
            println!("Coverage stats: {:?}", stats);
            assert!(stats.total_lines > 0, "Should have recorded at least one line");
        }
    }
}

#[test]
fn test_line_coverage_control_flow() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn test_if(n: i32) -> i32:
    if n > 0:
        return 1
    else:
        return 0

main = test_if(5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 1);

    if let Some(cov) = get_coverage() {
        if let Ok(cov) = cov.lock() {
            let stats = cov.stats();
            println!("Function coverage: {} functions", stats.total_functions);
            assert!(cov.was_function_called("test_if"), "test_if should have been called");
        }
    }
}

#[test]
fn test_line_coverage_loop() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn sum_to_n(n: i32) -> i32:
    var result = 0
    var i = 0
    while i < n:
        result = result + i
        i = i + 1
    result

main = sum_to_n(5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 10); // 0 + 1 + 2 + 3 + 4 = 10

    if let Some(cov) = get_coverage() {
        if let Ok(cov) = cov.lock() {
            assert!(cov.was_function_called("sum_to_n"), "sum_to_n should have been called");
        }
    }
}

#[test]
fn test_line_coverage_with_multiple_lines() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"val a = 1
val b = 2
val c = 3
main = a + b + c"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 6);

    if let Some(cov) = get_coverage() {
        if let Ok(cov) = cov.lock() {
            let files = cov.executed_files();
            println!("Executed files: {:?}", files);
            assert!(!files.is_empty(), "Should have executed at least one file");
        }
    }
}

#[test]
fn test_coverage_disabled_performance() {
    // This test runs without coverage enabled
    let code = r#"fn factorial(n: i32) -> i32:
    if n <= 1:
        return 1
    else:
        return n * factorial(n - 1)

main = factorial(5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 120);

    if !check_coverage_enabled() {
        println!("Coverage disabled - no coverage data collected");
    }
}

#[test]
fn test_decision_coverage_if_else() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn check_sign(n: i32) -> i32:
    if n > 0:
        return 1
    else:
        return -1

main = check_sign(10)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 1);
}

#[test]
fn test_decision_coverage_while() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn count_down(n: i32) -> i32:
    var count = 0
    while n > 0:
        count = count + 1
        n = n - 1
    count

main = count_down(3)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 3);
}

#[test]
fn test_decision_coverage_match() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn classify(x: i32) -> i32:
    match x:
        case 1:
            return 10
        case 2:
            return 20
        case _:
            return 0

main = classify(1)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 10);
}

#[test]
fn test_decision_coverage_elif() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn grade(score: i32) -> i32:
    if score >= 90:
        return 4
    elif score >= 80:
        return 3
    elif score >= 70:
        return 2
    else:
        return 1

main = grade(85)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 3);
}

#[test]
fn test_condition_coverage_and() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn test_and(x: i32, y: i32) -> i32:
    if (x > 0) && (y < 10):
        return 1
    else:
        return 0

main = test_and(5, 5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 1);
}

#[test]
fn test_condition_coverage_or() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn test_or(x: i32, y: i32) -> i32:
    if (x > 0) || (y < 0):
        return 1
    else:
        return 0

main = test_or(-5, -5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 1);
}

#[test]
fn test_condition_coverage_compound() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn test_complex(a: i32, b: i32, c: i32) -> i32:
    if (a > 0) && ((b < 10) || (c == 0)):
        return 1
    else:
        return 0

main = test_complex(5, 5, 0)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 1);
}

#[test]
fn test_condition_coverage_short_circuit_and() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn short_circuit_and(x: i32) -> i32:
    if (x < 0) && (x > 10):
        return 1
    else:
        return 0

main = short_circuit_and(-5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 0);
}

#[test]
fn test_condition_coverage_short_circuit_or() {
    if !check_coverage_enabled() {
        println!("Coverage disabled, skipping test");
        return;
    }

    let code = r#"fn short_circuit_or(x: i32) -> i32:
    if (x > 0) || (x < -100):
        return 1
    else:
        return 0

main = short_circuit_or(5)"#;

    let result = run_interpreter(code).unwrap();
    assert_eq!(result, 1);
}

// Regression test for seed_defer_skipped_on_question_mark_2026-11-30:
// `defer` must execute when an `Err` unwinds through a frame via `?`,
// mutating `self` inside that frame's scope rather than leaking onto the caller.
#[test]
fn test_interpreter_defer_runs_on_question_mark_propagation() {
    let code = r#"class Ctr:
    depth: i64

    me inner(n: i64) -> Result<i64, text>:
        self.depth = self.depth + 1
        defer self.depth = self.depth - 1
        if n == 99:
            return Err("boom")
        if n <= 0:
            return Ok(0)
        val r = self.inner(n - 1)?
        Ok(r + 1)

fn probe() -> i32:
    var c = Ctr(depth: 0)
    val ok_res = c.inner(5)
    if c.depth != 0:
        return 10 + c.depth as i32
    match ok_res:
        case Ok(v):
            if v != 5:
                return 20
        case Err(_):
            return 21
    val err_res = c.inner(102)
    if c.depth != 0:
        return 30 + c.depth as i32
    match err_res:
        case Err(msg):
            if msg != "boom":
                return 40
        case Ok(_):
            return 41
    1

main = probe()"#;

    assert_eq!(run_interpreter(code).unwrap(), 1);
}

#[test]
fn test_interpreter_defer_nested_block_and_lifo_on_question_mark() {
    let code = r#"var ORDER: i32 = 0

fn fail_step() -> Result<i32, text>:
    Err("nope")

fn outer(use_nested: bool) -> Result<i32, text>:
    defer ORDER = ORDER * 10 + 1
    defer ORDER = ORDER * 10 + 2
    if use_nested:
        defer ORDER = ORDER * 10 + 3
        val x = fail_step()?
        return Ok(x)
    Ok(0)

fn read_order() -> i32:
    val _ = outer(true)
    ORDER

main = read_order()"#;

    assert_eq!(run_interpreter(code).unwrap(), 321);
}
