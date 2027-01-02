//! BDD SFFI bridge for native/SMF test execution modes.
//!
//! Provides runtime SFFI functions that mirror the interpreter's BDD state
//! management (describe/it/expect), enabling compiled tests to use the same
//! BDD framework without the interpreter.
//!
//! These functions are called by Cranelift-compiled code via the runtime SFFI
//! linkage, using the same thread-local state pattern as the interpreter BDD.

use std::cell::RefCell;
use std::sync::atomic::{AtomicI64, Ordering};

use crate::value::core::RuntimeValue;

/// Max failure messages retained per example; further ones only bump a counter.
const BDD_FAILURE_CAP: usize = 16;

/// Every failing expect inside one example (bounded), instead of only the last.
#[derive(Clone, Debug, Default)]
struct BddFailures {
    msgs: Vec<String>,
    overflow: usize,
}

impl BddFailures {
    const fn new() -> Self {
        BddFailures {
            msgs: Vec::new(),
            overflow: 0,
        }
    }

    fn push(&mut self, msg: String) {
        if self.msgs.len() < BDD_FAILURE_CAP {
            self.msgs.push(msg);
        } else {
            self.overflow += 1;
        }
    }

    fn clear(&mut self) {
        self.msgs.clear();
        self.overflow = 0;
    }

    /// Messages joined by newline, with a "+N more" note when the cap was hit.
    fn summary(&self) -> Option<String> {
        if self.msgs.is_empty() {
            return None;
        }
        let mut out = self.msgs.join("\n");
        if self.overflow > 0 {
            out.push_str(&format!("\n+{} more", self.overflow));
        }
        Some(out)
    }
}

/// Record one failing expect (appends; earlier failures in the example are kept).
fn push_bdd_failure(msg: String) {
    BDD_FAILURE_MSG.with(|cell| cell.borrow_mut().push(msg));
}

// ============================================================================
// Thread-local BDD state (mirrors interpreter_call/bdd.rs)
// ============================================================================

/// A registered `before_each` or `after_each` hook entry.
/// Invalid handles (null, non-closure, or non-zero-arity closure) are stored as
/// `Invalid` so every example in the enclosing group records a failure rather
/// than silently passing or invoking an unsound ABI cast.
#[derive(Clone, Debug)]
enum BddHook {
    Closure(i64),
    Invalid(&'static str),
}

/// RAII snapshot of retained hooks currently executing. Holding an extra pin
/// for each closure across the invocation loop prevents reentrant
/// `rt_bdd_describe_end` or `rt_bdd_clear_state` calls inside a hook from
/// freeing either the running closure or queued hooks before they finish, and
/// guarantees pin release on both normal return and unwind.
struct RetainedHooks(Vec<BddHook>);

impl Drop for RetainedHooks {
    fn drop(&mut self) {
        release_bdd_hooks(std::mem::take(&mut self.0));
    }
}

thread_local! {
    /// Current indentation level for nested describe blocks
    static BDD_INDENT: RefCell<usize> = const { RefCell::new(0) };
    /// (passed, failed) of the current describe block, nested blocks included
    static BDD_COUNTS: RefCell<(usize, usize)> = const { RefCell::new((0, 0)) };
    /// The pairs of the enclosing describe blocks, saved while a nested one runs
    static BDD_OUTER_COUNTS: RefCell<Vec<(usize, usize)>> = const { RefCell::new(Vec::new()) };
    /// Whether the current it-block's expect has failed
    static BDD_EXPECT_FAILED: RefCell<bool> = const { RefCell::new(false) };
    /// Whether we are inside an it-block
    static BDD_INSIDE_IT: RefCell<bool> = const { RefCell::new(false) };
    /// Failure messages from expect
    static BDD_FAILURE_MSG: RefCell<BddFailures> = const { RefCell::new(BddFailures::new()) };
    /// Stack of describe block names (for nested output)
    static BDD_DESCRIBE_STACK: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// Accumulated results across all describe blocks: Vec<(total, failed)>
    static BDD_RESULTS: RefCell<Vec<(usize, usize)>> = const { RefCell::new(Vec::new()) };
    /// Examples declared skipped/pending (`skip`, `skip_it`, `pending`, `planned`)
    static BDD_SKIPPED: RefCell<usize> = const { RefCell::new(0) };
    /// Before-each hooks (stack per nesting level)
    static BDD_BEFORE_EACH: RefCell<Vec<Vec<BddHook>>> = RefCell::new(vec![vec![]]);
    /// After-each hooks (stack per nesting level)
    static BDD_AFTER_EACH: RefCell<Vec<Vec<BddHook>>> = RefCell::new(vec![vec![]]);
}

// ============================================================================
// Helper: read a string from (ptr, len)
// ============================================================================

unsafe fn read_str(ptr: i64, len: i64) -> String {
    if ptr == 0 || len <= 0 {
        return String::new();
    }
    let slice = std::slice::from_raw_parts(ptr as *const u8, len as usize);
    String::from_utf8_lossy(slice).into_owned()
}

fn indent_str(level: usize) -> String {
    "  ".repeat(level)
}

/// Validate a runtime closure handle as a zero-argument BDD hook.
/// Returns `Ok(func_ptr)` if the handle is a live `RuntimeClosure` whose
/// recorded boundary facts (when present) do not declare arity >= 1.
fn validate_bdd_hook_closure(block: i64) -> Result<*const u8, &'static str> {
    if block == 0 {
        return Err("BDD hook expected a zero-argument closure, got null/nil");
    }
    let rv = RuntimeValue(block as u64);
    let func_ptr = super::objects::rt_closure_func_ptr(rv);
    if func_ptr.is_null() {
        return Err("BDD hook expected a zero-argument closure, got non-closure value");
    }
    let facts = super::objects::rt_closure_boundary_facts(rv);
    let encoded_arity = (facts & super::objects::CLOSURE_FACTS_ARITY_MASK) >> super::objects::CLOSURE_FACTS_ARITY_SHIFT;
    // Boundary facts encode `arity + 1` (0 = unset, 1 = 0-arg, >= 2 = arity >= 1).
    if encoded_arity >= 2 {
        return Err("BDD hook expected a zero-argument closure, got closure requiring arguments");
    }
    Ok(func_ptr)
}

/// Invoke a registered BDD hook (`extern "C" fn(RuntimeValue) -> RuntimeValue`).
/// Invalid hook entries record an example failure instead of silently succeeding
/// or performing an unsound ABI cast.
fn invoke_bdd_hook(hook: &BddHook) {
    match hook {
        BddHook::Invalid(msg) => {
            BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
            push_bdd_failure((*msg).to_string());
        }
        BddHook::Closure(block) => match validate_bdd_hook_closure(*block) {
            Ok(func_ptr) => {
                let rv = RuntimeValue(*block as u64);
                let func: extern "C" fn(RuntimeValue) -> RuntimeValue = unsafe { std::mem::transmute(func_ptr) };
                let _ = func(rv);
            }
            Err(msg) => {
                BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
                push_bdd_failure(msg.to_string());
            }
        },
    }
}

/// Release pins held on hook closures popped from a finished describe group,
/// cleared state, or an invocation snapshot guard.
fn release_bdd_hooks(hooks: Vec<BddHook>) {
    for hook in hooks {
        if let BddHook::Closure(block) = hook {
            if block != 0 {
                super::objects::rt_closure_release(RuntimeValue(block as u64));
            }
        }
    }
}

/// Snapshot and retain all active `before_each` hooks while holding the stack
/// borrow, so reentrant `rt_bdd_describe_end` / `rt_bdd_clear_state` cannot
/// free them mid-execution.
fn snapshot_before_each_hooks() -> RetainedHooks {
    let hooks = BDD_BEFORE_EACH.with(|cell| {
        let stack = cell.borrow();
        let mut out = Vec::new();
        for level in stack.iter() {
            for hook in level {
                if let BddHook::Closure(block) = hook {
                    super::objects::rt_closure_retain(RuntimeValue(*block as u64));
                }
                out.push(hook.clone());
            }
        }
        out
    });
    RetainedHooks(hooks)
}

/// Snapshot and retain all active `after_each` hooks (innermost to outermost
/// group, matching interpreter `bdd.rs`) while holding the stack borrow.
fn snapshot_after_each_hooks() -> RetainedHooks {
    let hooks = BDD_AFTER_EACH.with(|cell| {
        let stack = cell.borrow();
        let mut out = Vec::new();
        for level in stack.iter().rev() {
            for hook in level {
                if let BddHook::Closure(block) = hook {
                    super::objects::rt_closure_retain(RuntimeValue(*block as u64));
                }
                out.push(hook.clone());
            }
        }
        out
    });
    RetainedHooks(hooks)
}

/// Run all active `before_each` hooks from outermost to innermost group (registration order within each group).
fn run_before_each_hooks() {
    let guard = snapshot_before_each_hooks();
    for hook in &guard.0 {
        invoke_bdd_hook(hook);
    }
}

/// Run all active `after_each` hooks from innermost to outermost group (matching interpreter `bdd.rs`).
fn run_after_each_hooks() {
    let guard = snapshot_after_each_hooks();
    for hook in &guard.0 {
        invoke_bdd_hook(hook);
    }
}

// ============================================================================
// SFFI Functions
// ============================================================================

/// Start a describe block. Prints the description and pushes nesting level.
/// Called at the beginning of each `describe "..." { ... }` block.
#[no_mangle]
pub extern "C" fn rt_bdd_describe_start(name_ptr: i64, name_len: i64) {
    let name = unsafe { read_str(name_ptr, name_len) };

    BDD_INDENT.with(|cell| {
        let indent = *cell.borrow();
        println!("{}{}", indent_str(indent), name);
    });

    BDD_DESCRIBE_STACK.with(|cell| cell.borrow_mut().push(name));
    BDD_INDENT.with(|cell| *cell.borrow_mut() += 1);
    let outer = BDD_COUNTS.with(|cell| cell.replace((0, 0)));
    BDD_OUTER_COUNTS.with(|cell| cell.borrow_mut().push(outer));
    BDD_BEFORE_EACH.with(|cell| cell.borrow_mut().push(vec![]));
    BDD_AFTER_EACH.with(|cell| cell.borrow_mut().push(vec![]));
}

/// End a describe block. Prints summary "X examples, Y failures" and pops nesting.
#[no_mangle]
pub extern "C" fn rt_bdd_describe_end() {
    let (passed, failed) = BDD_COUNTS.with(|cell| *cell.borrow());
    let total = passed + failed;

    BDD_INDENT.with(|cell| {
        let indent = (*cell.borrow()).saturating_sub(1);
        *cell.borrow_mut() = indent;

        if failed == 0 {
            println!("{}\x1b[32m{} examples, 0 failures\x1b[0m", indent_str(indent), total);
        } else {
            println!(
                "{}\x1b[31m{} examples, {} failures\x1b[0m",
                indent_str(indent),
                total,
                failed
            );
        }
    });

    // A nested block hands its counts to the enclosing block, which a nested
    // start had set to (0, 0) for good: a failure before the nested block was
    // lost and the nested examples were counted once per level. BDD_RESULTS
    // gets one row per top-level block, so its sum counts each example once.
    let outer = BDD_OUTER_COUNTS.with(|cell| cell.borrow_mut().pop());
    let top_level = BDD_OUTER_COUNTS.with(|cell| cell.borrow().is_empty());
    if top_level {
        BDD_RESULTS.with(|cell| cell.borrow_mut().push((total, failed)));
    }
    let (outer_passed, outer_failed) = outer.unwrap_or((0, 0));
    BDD_COUNTS.with(|cell| *cell.borrow_mut() = (outer_passed + passed, outer_failed + failed));

    BDD_DESCRIBE_STACK.with(|cell| cell.borrow_mut().pop());
    let popped_before = BDD_BEFORE_EACH.with(|cell| {
        let mut stack = cell.borrow_mut();
        if stack.len() > 1 {
            stack.pop()
        } else {
            None
        }
    });
    let popped_after = BDD_AFTER_EACH.with(|cell| {
        let mut stack = cell.borrow_mut();
        if stack.len() > 1 {
            stack.pop()
        } else {
            None
        }
    });
    if let Some(hooks) = popped_before {
        release_bdd_hooks(hooks);
    }
    if let Some(hooks) = popped_after {
        release_bdd_hooks(hooks);
    }
}

/// Start an it-block. Resets expectation state.
/// Called at the beginning of each `it "..." { ... }` block.
/// Process-wide cumulative example counters read by std.spec through
/// `rt_bdd_executed_total` / `rt_bdd_failed_total` (the per-describe BDD_COUNTS
/// is reset when a top-level describe ends). Atomic: examples may be recorded
/// from any carrier thread.
static BDD_TOTAL_PASSED: AtomicI64 = AtomicI64::new(0);
static BDD_TOTAL_FAILED: AtomicI64 = AtomicI64::new(0);

#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_bdd_record_result(passed: i64) {
    if passed != 0 {
        BDD_TOTAL_PASSED.fetch_add(1, Ordering::SeqCst);
    } else {
        BDD_TOTAL_FAILED.fetch_add(1, Ordering::SeqCst);
    }
}

#[no_mangle]
pub extern "C" fn rt_bdd_executed_total() -> i64 {
    BDD_TOTAL_PASSED.load(Ordering::SeqCst) + BDD_TOTAL_FAILED.load(Ordering::SeqCst)
}

#[no_mangle]
pub extern "C" fn rt_bdd_failed_total() -> i64 {
    BDD_TOTAL_FAILED.load(Ordering::SeqCst)
}

fn bdd_it_start_inner(name: String, run_hooks: bool) {
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = false);
    BDD_FAILURE_MSG.with(|cell| cell.borrow_mut().clear());
    BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);

    BDD_INDENT.with(|cell| {
        let indent = *cell.borrow();
        print!("{}  {}", indent_str(indent), name);
    });

    if run_hooks {
        run_before_each_hooks();
    }
}

fn bdd_it_end_inner(passed: i64, run_hooks: bool) {
    if run_hooks {
        run_after_each_hooks();
    }

    BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = false);

    let expect_failed = BDD_EXPECT_FAILED.with(|cell| *cell.borrow());
    let actually_passed = passed != 0 && !expect_failed;
    rt_bdd_record_result(if actually_passed { 1 } else { 0 });

    if actually_passed {
        println!(" \x1b[32m✓\x1b[0m");
    } else {
        println!(" \x1b[31m✗\x1b[0m");
        // Print failure messages if available
        BDD_FAILURE_MSG.with(|cell| {
            if let Some(msg) = cell.borrow().summary() {
                BDD_INDENT.with(|indent_cell| {
                    let indent = *indent_cell.borrow();
                    println!("{}    \x1b[31m{}\x1b[0m", indent_str(indent), msg);
                });
            }
        });
    }

    BDD_COUNTS.with(|cell| {
        let (ref mut p, ref mut f) = *cell.borrow_mut();
        if actually_passed {
            *p += 1;
        } else {
            *f += 1;
        }
    });
}

#[no_mangle]
pub extern "C" fn rt_bdd_it_start(name_ptr: i64, name_len: i64) {
    let name = unsafe { read_str(name_ptr, name_len) };
    bdd_it_start_inner(name, true);
}

/// End an it-block. Runs active after_each hooks, then updates counts and prints pass/fail indicator.
/// `passed` is 1 if the test passed (no expect failures), 0 if failed.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_bdd_it_end(passed: i64) {
    bdd_it_end_inner(passed, true);
}

/// Check if current it-block's expect has failed.
/// Returns 1 if failed, 0 if not.
#[no_mangle]
pub extern "C" fn rt_bdd_has_failure() -> i64 {
    BDD_EXPECT_FAILED.with(|cell| if *cell.borrow() { 1 } else { 0 })
}

/// Set expectation as failed with a message.
/// Called by expect matchers when assertion fails.
#[no_mangle]
pub extern "C" fn rt_bdd_expect_fail(msg_ptr: i64, msg_len: i64) {
    let msg = unsafe { read_str(msg_ptr, msg_len) };
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
    push_bdd_failure(msg);
}

/// Simple equality expectation: check if actual == expected (both as RuntimeValue i64).
/// Sets failure state if not equal.
#[no_mangle]
pub extern "C" fn rt_bdd_expect_eq(actual: i64, expected: i64) {
    if actual != expected {
        let msg = format!("Expected {} to equal {}", actual, expected);
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        push_bdd_failure(msg);
    }
}

/// Truthy expectation: check if value is truthy (non-zero, non-nil).
/// RuntimeValue encoding: 0 = nil, bool false uses special tag.
#[no_mangle]
pub extern "C" fn rt_bdd_expect_truthy(value: i64) {
    let rv = RuntimeValue(value as u64);
    let is_truthy = !rv.is_nil() && rv.0 != 0;
    if !is_truthy {
        let msg = format!("Expected value to be truthy, got {}", value);
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        push_bdd_failure(msg);
    }
}

/// Register a before_each callback (as a tagged zero-arg RuntimeClosure value).
/// Invalid or non-zero-arity values are recorded as failing hooks so examples
/// in this group fail closed rather than silently passing or mis-calling.
#[no_mangle]
pub extern "C" fn rt_bdd_before_each(block: i64) {
    let entry = match validate_bdd_hook_closure(block) {
        Ok(_) => {
            super::objects::rt_closure_retain(RuntimeValue(block as u64));
            BddHook::Closure(block)
        }
        Err(msg) => BddHook::Invalid(msg),
    };
    BDD_BEFORE_EACH.with(|cell| {
        let mut stack = cell.borrow_mut();
        if stack.is_empty() {
            stack.push(vec![]);
        }
        if let Some(last) = stack.last_mut() {
            last.push(entry);
        }
    });
}

/// Register an after_each callback (as a tagged zero-arg RuntimeClosure value).
/// Invalid or non-zero-arity values are recorded as failing hooks so examples
/// in this group fail closed rather than silently passing or mis-calling.
#[no_mangle]
pub extern "C" fn rt_bdd_after_each(block: i64) {
    let entry = match validate_bdd_hook_closure(block) {
        Ok(_) => {
            super::objects::rt_closure_retain(RuntimeValue(block as u64));
            BddHook::Closure(block)
        }
        Err(msg) => BddHook::Invalid(msg),
    };
    BDD_AFTER_EACH.with(|cell| {
        let mut stack = cell.borrow_mut();
        if stack.is_empty() {
            stack.push(vec![]);
        }
        if let Some(last) = stack.last_mut() {
            last.push(entry);
        }
    });
}

/// Format and print final results summary.
/// Prints total "X examples, Y failures" aggregating all describe blocks.
/// Returns the total number of failures (for exit code).
#[no_mangle]
pub extern "C" fn rt_bdd_format_results() -> i64 {
    let (total, total_failed) = BDD_RESULTS.with(|cell| {
        let results = cell.borrow();
        let mut total = 0usize;
        let mut failed = 0usize;
        for (t, f) in results.iter() {
            total += t;
            failed += f;
        }
        (total, failed)
    });

    if total_failed == 0 {
        println!("\n\x1b[32m{} examples, 0 failures\x1b[0m", total);
    } else {
        println!("\n\x1b[31m{} examples, {} failures\x1b[0m", total, total_failed);
    }

    total_failed as i64
}

/// Snapshot the per-describe-block accumulated results without clearing.
/// Returns a Vec of `(total_examples, failed_examples)` — one entry per
/// completed top-level describe block, nested blocks included in it.
///
/// Used by the test runner (compile / SMF / native modes) to recover
/// authoritative pass/fail counts directly from the in-process BDD state.
/// This bypasses stdout-parsing, which is unreliable because
/// `rt_bdd_describe_end` writes its `"X examples, Y failures"` line via
/// Rust `println!` — bypassing the Simple-side stdout capture buffer.
pub fn rt_bdd_snapshot_results() -> Vec<(usize, usize)> {
    BDD_RESULTS.with(|cell| cell.borrow().clone())
}

/// Count one skipped/pending example. Compiled specs call this beside the
/// std.spec `skip`/`skip_it`/`pending`/`planned` body, whose only effect is a
/// printed line, so the verdict's `skipped=` matches the interpreter.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_bdd_note_skip() {
    BDD_SKIPPED.with(|cell| *cell.borrow_mut() += 1);
}

/// Literal skip tags have no tracked justification. Match the critical
/// profile rejection of skip_it in std.spec.skip_governance.
pub fn skip_tag_rejected() -> bool {
    matches!(
        std::env::var("SIMPLE_SAFETY_PROFILE").unwrap_or_default().trim().to_ascii_lowercase().as_str(),
        "critical" | "verified" | "mission-critical" | "mission_critical"
    )
}

#[no_mangle]
pub extern "C" fn rt_bdd_skip_tag_rv(name: i64) {
    let name_str = unsafe { rv_to_string(RuntimeValue(name as u64)) };
    if skip_tag_rejected() {
        bdd_it_start_inner(name_str, false);
        push_bdd_failure("Skip tag requires a tracked reason under critical".to_string());
        bdd_it_end_inner(0, false);
    } else {
        rt_bdd_note_skip();
        println!("  {} (skipped)", name_str);
    }
}

/// Skipped examples counted by `rt_bdd_note_skip` since the last clear.
pub fn rt_bdd_skipped_count() -> usize {
    BDD_SKIPPED.with(|cell| *cell.borrow())
}

/// Clear all BDD state (called between test files or at startup).
#[no_mangle]
pub extern "C" fn rt_bdd_clear_state() {
    BDD_INDENT.with(|cell| *cell.borrow_mut() = 0);
    BDD_COUNTS.with(|cell| *cell.borrow_mut() = (0, 0));
    BDD_OUTER_COUNTS.with(|cell| cell.borrow_mut().clear());
    BDD_TOTAL_PASSED.store(0, Ordering::SeqCst);
    BDD_TOTAL_FAILED.store(0, Ordering::SeqCst);
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = false);
    BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = false);
    BDD_FAILURE_MSG.with(|cell| cell.borrow_mut().clear());
    BDD_DESCRIBE_STACK.with(|cell| cell.borrow_mut().clear());
    BDD_RESULTS.with(|cell| cell.borrow_mut().clear());
    BDD_SKIPPED.with(|cell| *cell.borrow_mut() = 0);
    let old_before = BDD_BEFORE_EACH.with(|cell| cell.replace(vec![vec![]]));
    let old_after = BDD_AFTER_EACH.with(|cell| cell.replace(vec![vec![]]));
    for level in old_before {
        release_bdd_hooks(level);
    }
    for level in old_after {
        release_bdd_hooks(level);
    }
}

// ============================================================================
// RuntimeValue-based wrappers (for Cranelift codegen)
// ============================================================================

/// Extract a string from a RuntimeValue, returning the string content.
unsafe fn rv_to_string(rv: RuntimeValue) -> String {
    if rv.is_nil() {
        return String::new();
    }
    if rv.is_heap() {
        let ptr = rv.as_heap_ptr();
        if (*ptr).object_type == crate::value::heap::HeapObjectType::String {
            let str_ptr = ptr as *const super::collections::RuntimeString;
            return (*str_ptr).as_str().to_string();
        }
    }
    format!("{}", rv.as_int())
}

/// describe_start accepting a RuntimeValue string.
#[no_mangle]
pub extern "C" fn rt_bdd_describe_start_rv(name_rv: i64) {
    let name = unsafe { rv_to_string(RuntimeValue(name_rv as u64)) };

    BDD_INDENT.with(|cell| {
        let indent = *cell.borrow();
        println!("{}{}", indent_str(indent), name);
    });

    BDD_DESCRIBE_STACK.with(|cell| cell.borrow_mut().push(name));
    BDD_INDENT.with(|cell| *cell.borrow_mut() += 1);
    let outer = BDD_COUNTS.with(|cell| cell.replace((0, 0)));
    BDD_OUTER_COUNTS.with(|cell| cell.borrow_mut().push(outer));
    BDD_BEFORE_EACH.with(|cell| cell.borrow_mut().push(vec![]));
    BDD_AFTER_EACH.with(|cell| cell.borrow_mut().push(vec![]));
}

/// it_start accepting a RuntimeValue string.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_bdd_it_start_rv(name_rv: i64) {
    let name = unsafe { rv_to_string(RuntimeValue(name_rv as u64)) };
    bdd_it_start_inner(name, true);
}

/// Render a RuntimeValue as a human-readable string for failure messages.
///
/// Unlike `rv_to_string` (which only handles String heap objects), this
/// also unwraps tagged ints / floats / bools / nil so failure messages
/// show meaningful values instead of raw 64-bit slot bits.
unsafe fn rv_to_display(value: i64) -> String {
    let rv = RuntimeValue(value as u64);
    if rv.is_nil() {
        return "nil".to_string();
    }
    if rv.is_bool() {
        return if rv.as_bool() {
            "true".to_string()
        } else {
            "false".to_string()
        };
    }
    if rv.is_int() {
        return rv.as_int().to_string();
    }
    if rv.is_float() {
        return rv.as_float().to_string();
    }
    if rv.is_heap() {
        if let Some(rendered) = crate::value::sffi::io_print::try_display_value_struct(rv) {
            return rendered;
        }
        if rv.heap_type().is_some() {
            return crate::value::sffi::io_print::value_to_display_string(rv);
        }
        // Likely a raw untagged integer or invalid pointer — fall through.
    }
    // Native codegen integers arrive untagged; print the raw signed value
    // so the message stays readable.
    format!("{}", value)
}

/// expect_eq accepting RuntimeValues directly.
///
/// Uses semantic equality (`rt_native_eq`) — same logic as the
/// compiler's native `==` operator — so it correctly handles:
/// - identical raw bits (fast path: ints, same-pointer strings, bools, nil)
/// - heap-tagged strings allocated at distinct addresses (content compare)
/// - native-codegen raw untagged integers
///
/// Previously used `RuntimeValue`'s derived `PartialEq`, which only
/// compares raw u64 slot bits — that false-failed on
/// `expect "ok" == "ok"` because two `rt_string_new` calls return distinct
/// heap pointers.
#[no_mangle]
pub extern "C" fn rt_bdd_expect_eq_rv(actual: i64, expected: i64) {
    let equal = crate::value::sffi::equality::rt_native_eq(actual, expected) == 1;
    if !equal {
        let actual_str = unsafe { rv_to_display(actual) };
        let expected_str = unsafe { rv_to_display(expected) };
        let msg = format!("Expected {} to equal {}", actual_str, expected_str);
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        push_bdd_failure(msg);
    }
}

/// std.spec `fail(msg)` / `fail_assertion(msg)` / `fail_test(msg)` on the
/// compiled lane.
///
/// Twin of the interpreter builtin (`interpreter_call/bdd.rs`
/// `record_assertion_failure`): inside an `it` it marks the example failed
/// with `msg`; outside any `it` there is no harness to record it, so it is
/// fatal (non-zero exit), never silent.
#[no_mangle]
pub extern "C" fn rt_bdd_fail_rv(msg_rv: i64) {
    let msg = unsafe { rv_to_string(RuntimeValue(msg_rv as u64)) };
    if !BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
        eprintln!("{msg} (assertion outside an `it` block has no spec harness to record it)");
        std::process::exit(1);
    }
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
    push_bdd_failure(msg);
}

/// expect_truthy accepting a RuntimeValue.
///
/// A value is truthy when it is not nil and not bool-false and not the
/// integer 0. This mirrors the interpreter's `is_truthy` semantics and
/// correctly handles native-codegen results, where:
/// - bool comparisons may arrive as raw 0/1 (untagged i64) — tag bits of
///   raw `1` happen to match TAG_HEAP, so the previous `as_bool()`-only
///   check rejected real bool-true comparison results.
/// - tagged `RuntimeValue::TRUE` / `RuntimeValue::FALSE` arrive when the
///   SMF wrapper passes a literal `true` / `false`.
/// - tagged ints (`RuntimeValue::from_int`) arrive when the spec inlines
///   helper bodies.
#[no_mangle]
pub extern "C" fn rt_bdd_expect_truthy_rv(value: i64) {
    let rv = RuntimeValue(value as u64);
    // Tagged-bool path: respect explicit false.
    let is_truthy = if rv.is_bool() {
        rv.as_bool()
    } else if rv.is_nil() {
        false
    } else if rv.is_int() {
        rv.as_int() != 0
    } else if rv.is_heap() {
        // Heap-tagged: real heap pointers are above MIN_HEAP_ADDR. Raw
        // untagged ints (native codegen) like `1` look like TAG_HEAP with
        // a near-zero pointer — treat any non-zero raw value as truthy.
        const MIN_HEAP_ADDR: usize = 0x100000;
        let ptr = rv.as_heap_ptr();
        if !ptr.is_null() && (ptr as usize) >= MIN_HEAP_ADDR {
            true
        } else {
            // Treat as raw untagged value: non-zero is truthy.
            value != 0
        }
    } else {
        // Floats / specials other than nil/bool: anything non-zero is truthy.
        value != 0
    };
    if !is_truthy {
        let display = unsafe { rv_to_display(value) };
        let msg = format!("Expected value to be truthy, got {}", display);
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        push_bdd_failure(msg);
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bdd_describe_start_end() {
        rt_bdd_clear_state();
        let name = "TestSuite";
        rt_bdd_describe_start(name.as_ptr() as i64, name.len() as i64);
        rt_bdd_describe_end();
        // Should have recorded one result block with 0 total
        BDD_RESULTS.with(|cell| {
            assert_eq!(cell.borrow().len(), 1);
            assert_eq!(cell.borrow()[0], (0, 0));
        });
    }

    fn group(name: &str) {
        rt_bdd_describe_start(name.as_ptr() as i64, name.len() as i64);
    }

    fn example(passed: i64) {
        rt_bdd_it_start("e".as_ptr() as i64, 1);
        rt_bdd_it_end(passed);
    }

    /// A failure before a nested block, an example after it, two levels of
    /// nesting and a second top-level block: each example is counted once.
    #[test]
    fn nested_blocks_keep_the_counts_of_the_enclosing_block() {
        rt_bdd_clear_state();
        group("outer");
        example(0);
        group("inner");
        example(1);
        group("innermost");
        example(0);
        rt_bdd_describe_end();
        assert_eq!(BDD_COUNTS.with(|cell| *cell.borrow()), (1, 1), "inner after innermost");
        example(1);
        rt_bdd_describe_end();
        assert_eq!(BDD_COUNTS.with(|cell| *cell.borrow()), (2, 2), "outer after inner");
        example(1);
        rt_bdd_describe_end();
        group("second");
        example(1);
        rt_bdd_describe_end();
        assert_eq!(rt_bdd_snapshot_results(), vec![(5, 2), (1, 0)]);
    }

    #[test]
    fn test_bdd_it_pass() {
        rt_bdd_clear_state();
        let desc = "Test";
        rt_bdd_describe_start(desc.as_ptr() as i64, desc.len() as i64);

        let it_name = "should work";
        rt_bdd_it_start(it_name.as_ptr() as i64, it_name.len() as i64);
        rt_bdd_it_end(1); // passed

        rt_bdd_describe_end();

        BDD_RESULTS.with(|cell| {
            assert_eq!(cell.borrow()[0], (1, 0)); // 1 total, 0 failed
        });
    }

    #[test]
    fn test_bdd_it_fail() {
        rt_bdd_clear_state();
        let desc = "Test";
        rt_bdd_describe_start(desc.as_ptr() as i64, desc.len() as i64);

        let it_name = "should fail";
        rt_bdd_it_start(it_name.as_ptr() as i64, it_name.len() as i64);
        rt_bdd_expect_eq(1, 2); // will fail
        rt_bdd_it_end(1); // passed=1 but expect failed

        rt_bdd_describe_end();

        BDD_RESULTS.with(|cell| {
            assert_eq!(cell.borrow()[0], (1, 1)); // 1 total, 1 failed
        });
    }

    #[test]
    fn test_bdd_expect_truthy() {
        rt_bdd_clear_state();
        // RuntimeValue for integer 42
        let val = RuntimeValue::from_int(42);
        rt_bdd_expect_truthy(val.0 as i64);
        assert_eq!(rt_bdd_has_failure(), 0);
    }

    #[test]
    fn test_bdd_format_results() {
        rt_bdd_clear_state();
        BDD_RESULTS.with(|cell| {
            cell.borrow_mut().push((5, 1));
            cell.borrow_mut().push((3, 0));
        });
        let failures = rt_bdd_format_results();
        assert_eq!(failures, 1);
    }

    fn failure_summary() -> Option<String> {
        BDD_FAILURE_MSG.with(|cell| cell.borrow().summary())
    }

    fn expect_fail(msg: &str) {
        rt_bdd_expect_fail(msg.as_ptr() as i64, msg.len() as i64);
    }

    fn runtime_string(msg: &str) -> RuntimeValue {
        unsafe { crate::value::rt_string_new(msg.as_ptr(), msg.len() as u64) }
    }

    fn overflow_failure_slot() {
        for _ in 0..=BDD_FAILURE_CAP {
            expect_fail("discarded");
        }
    }

    #[test]
    fn test_bdd_failures_accumulate_in_order() {
        rt_bdd_clear_state();
        expect_fail("first");
        expect_fail("second");

        assert_eq!(failure_summary().as_deref(), Some("first\nsecond"));
        assert_eq!(rt_bdd_has_failure(), 1);
    }

    #[test]
    fn test_bdd_all_failure_entry_points_accumulate() {
        rt_bdd_clear_state();
        let name = "all failure entry points";
        rt_bdd_it_start(name.as_ptr() as i64, name.len() as i64);

        expect_fail("explicit");
        rt_bdd_expect_eq(1, 2);
        rt_bdd_expect_truthy(0);
        rt_bdd_expect_eq_rv(RuntimeValue::from_int(3).0 as i64, RuntimeValue::from_int(4).0 as i64);
        rt_bdd_expect_truthy_rv(RuntimeValue::FALSE.0 as i64);
        rt_bdd_fail_rv(runtime_string("fail_rv").0 as i64);

        let expected = concat!(
            "explicit\n",
            "Expected 1 to equal 2\n",
            "Expected value to be truthy, got 0\n",
            "Expected 3 to equal 4\n",
            "Expected value to be truthy, got false\n",
            "fail_rv"
        );
        assert_eq!(failure_summary().as_deref(), Some(expected));
    }

    #[test]
    fn test_bdd_failure_accumulator_resets() {
        rt_bdd_clear_state();

        overflow_failure_slot();
        let raw_name = "raw reset";
        rt_bdd_it_start(raw_name.as_ptr() as i64, raw_name.len() as i64);
        assert_eq!(failure_summary(), None);
        assert_eq!(rt_bdd_has_failure(), 0);
        expect_fail("raw");
        assert_eq!(failure_summary().as_deref(), Some("raw"));

        overflow_failure_slot();
        rt_bdd_it_start_rv(runtime_string("rv reset").0 as i64);
        assert_eq!(failure_summary(), None);
        assert_eq!(rt_bdd_has_failure(), 0);
        expect_fail("rv");
        assert_eq!(failure_summary().as_deref(), Some("rv"));

        overflow_failure_slot();
        rt_bdd_clear_state();
        assert_eq!(failure_summary(), None);
        assert_eq!(rt_bdd_has_failure(), 0);
        expect_fail("clear");
        assert_eq!(failure_summary().as_deref(), Some("clear"));
    }

    #[test]
    fn test_bdd_failures_are_bounded_with_more_note() {
        rt_bdd_clear_state();
        for i in 0..20 {
            expect_fail(&format!("failure-{i}"));
        }

        let retained = (0..BDD_FAILURE_CAP)
            .map(|i| format!("failure-{i}"))
            .collect::<Vec<_>>()
            .join("\n");
        let expected = format!("{retained}\n+4 more");
        assert_eq!(failure_summary().as_deref(), Some(expected.as_str()));
        BDD_FAILURE_MSG.with(|cell| {
            let failures = cell.borrow();
            assert_eq!(failures.msgs.len(), BDD_FAILURE_CAP);
            assert_eq!(failures.overflow, 4);
        });
    }

    #[test]
    fn test_bdd_before_each_and_after_each_order_failure_and_scoping() {
        use std::sync::Mutex;
        static LOG: Mutex<Vec<&'static str>> = Mutex::new(Vec::new());

        extern "C" fn outer_before(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("outer_before");
            RuntimeValue::NIL
        }
        extern "C" fn inner_before(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("inner_before");
            RuntimeValue::NIL
        }
        extern "C" fn inner_after(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("inner_after");
            RuntimeValue::NIL
        }
        extern "C" fn outer_after(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("outer_after");
            RuntimeValue::NIL
        }
        extern "C" fn failing_before(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("failing_before");
            rt_bdd_expect_eq(1, 2);
            RuntimeValue::NIL
        }
        extern "C" fn failing_after(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("failing_after");
            rt_bdd_expect_eq(3, 4);
            RuntimeValue::NIL
        }

        LOG.lock().unwrap().clear();
        rt_bdd_clear_state();
        let (_, _, pins_before) = crate::value::objects::closure_pin_stats();

        let ob = crate::value::objects::rt_closure_new(outer_before as *const u8, 0);
        let ib = crate::value::objects::rt_closure_new(inner_before as *const u8, 0);
        let ia = crate::value::objects::rt_closure_new(inner_after as *const u8, 0);
        let oa = crate::value::objects::rt_closure_new(outer_after as *const u8, 0);
        let fb = crate::value::objects::rt_closure_new(failing_before as *const u8, 0);
        let fa = crate::value::objects::rt_closure_new(failing_after as *const u8, 0);

        group("outer");
        rt_bdd_before_each(ob.0 as i64);
        rt_bdd_after_each(oa.0 as i64);

        group("inner");
        rt_bdd_before_each(ib.0 as i64);
        rt_bdd_after_each(ia.0 as i64);
        rt_bdd_it_start("nested_ex".as_ptr() as i64, 9);
        LOG.lock().unwrap().push("body_nested");
        rt_bdd_it_end(1);
        rt_bdd_describe_end(); // pops inner hooks

        rt_bdd_it_start("outer_ex".as_ptr() as i64, 8);
        LOG.lock().unwrap().push("body_outer");
        rt_bdd_it_end(1);
        rt_bdd_describe_end(); // pops outer hooks

        // Sibling group sees no leaked hooks from outer; failing before_each fails example,
        // and after_each still runs when example fails.
        group("sibling_fail_before");
        rt_bdd_before_each(fb.0 as i64);
        rt_bdd_after_each(oa.0 as i64);
        rt_bdd_it_start("ex_fb".as_ptr() as i64, 5);
        LOG.lock().unwrap().push("body_fb");
        rt_bdd_it_end(1);
        rt_bdd_describe_end();

        // Failing after_each fails a passing example.
        group("sibling_fail_after");
        rt_bdd_after_each(fa.0 as i64);
        rt_bdd_it_start("ex_fa".as_ptr() as i64, 5);
        LOG.lock().unwrap().push("body_fa");
        rt_bdd_it_end(1);
        rt_bdd_describe_end();

        assert_eq!(
            *LOG.lock().unwrap(),
            vec![
                "outer_before",
                "inner_before",
                "body_nested",
                "inner_after",
                "outer_after",
                "outer_before",
                "body_outer",
                "outer_after",
                "failing_before",
                "body_fb",
                "outer_after",
                "body_fa",
                "failing_after",
            ]
        );
        assert_eq!(rt_bdd_snapshot_results(), vec![(2, 0), (1, 1), (1, 1)]);
        let (_, _, pins_after) = crate::value::objects::closure_pin_stats();
        assert_eq!(pins_after, pins_before, "describe_end must release all retained hook pins");

        rt_bdd_clear_state();
    }

    #[test]
    fn test_bdd_reentrant_clear_and_describe_end_retain_snapshot_without_uaf_or_pin_leak() {
        use std::sync::Mutex;
        static LOG: Mutex<Vec<&'static str>> = Mutex::new(Vec::new());

        extern "C" fn hook_calls_describe_end(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("hook1_describe_end");
            rt_bdd_describe_end();
            RuntimeValue::NIL
        }
        extern "C" fn hook_calls_clear(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("hook1_clear");
            rt_bdd_clear_state();
            RuntimeValue::NIL
        }
        extern "C" fn queued_hook(_: RuntimeValue) -> RuntimeValue {
            LOG.lock().unwrap().push("queued_hook");
            RuntimeValue::NIL
        }

        LOG.lock().unwrap().clear();
        rt_bdd_clear_state();
        let (_, _, pins_before) = crate::value::objects::closure_pin_stats();

        let h_end = crate::value::objects::rt_closure_new(hook_calls_describe_end as *const u8, 0);
        let h_clear = crate::value::objects::rt_closure_new(hook_calls_clear as *const u8, 0);
        let h_q1 = crate::value::objects::rt_closure_new(queued_hook as *const u8, 0);
        let h_q2 = crate::value::objects::rt_closure_new(queued_hook as *const u8, 0);

        // Case 1: hook #1 calls rt_bdd_describe_end() while hook #2 is still queued.
        group("reentrant_end");
        rt_bdd_before_each(h_end.0 as i64);
        rt_bdd_before_each(h_q1.0 as i64);
        rt_bdd_it_start("ex1".as_ptr() as i64, 3);
        rt_bdd_it_end(1);

        // Case 2: hook #1 calls rt_bdd_clear_state() while hook #2 is still queued.
        group("reentrant_clear");
        rt_bdd_after_each(h_clear.0 as i64);
        rt_bdd_after_each(h_q2.0 as i64);
        rt_bdd_it_start("ex2".as_ptr() as i64, 3);
        rt_bdd_it_end(1);

        assert_eq!(
            *LOG.lock().unwrap(),
            vec!["hook1_describe_end", "queued_hook", "hook1_clear", "queued_hook"]
        );
        let (_, _, pins_after) = crate::value::objects::closure_pin_stats();
        assert_eq!(
            pins_after, pins_before,
            "reentrant snapshot guard must release all pins without leak or UAF"
        );
        rt_bdd_clear_state();
    }

    #[test]
    fn test_bdd_invalid_and_nonzero_arity_hooks_fail_closed() {
        extern "C" fn dummy_one_arg(_: RuntimeValue) -> RuntimeValue {
            unreachable!("non-zero-arity closure must never be invoked")
        }

        rt_bdd_clear_state();
        let (_, _, pins_before) = crate::value::objects::closure_pin_stats();

        // 1. Null and non-closure (tagged int 42) fail the example rather than passing silently.
        group("invalid_handles");
        rt_bdd_before_each(0);
        rt_bdd_after_each(RuntimeValue::from_int(42).0 as i64);
        rt_bdd_it_start("bad_handles".as_ptr() as i64, 11);
        rt_bdd_it_end(1);
        rt_bdd_describe_end();

        // 2. Closure stamped with arity=1 (`(1 + 1) << ARITY_SHIFT`) is rejected without invoking.
        let one_arg = crate::value::objects::rt_closure_new(dummy_one_arg as *const u8, 0);
        let arity_one_facts = 2 << crate::value::objects::CLOSURE_FACTS_ARITY_SHIFT;
        crate::value::objects::rt_closure_set_boundary_facts(one_arg, arity_one_facts);
        group("bad_arity");
        rt_bdd_before_each(one_arg.0 as i64);
        rt_bdd_it_start("bad_arity_ex".as_ptr() as i64, 12);
        rt_bdd_it_end(1);
        rt_bdd_describe_end();

        assert_eq!(rt_bdd_snapshot_results(), vec![(1, 1), (1, 1)]);
        let (_, _, pins_after) = crate::value::objects::closure_pin_stats();
        assert_eq!(pins_after, pins_before, "rejected hooks must not leak closure pins");
        rt_bdd_clear_state();
    }
}
