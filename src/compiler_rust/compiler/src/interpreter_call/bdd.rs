// BDD testing framework for interpreter
// describe, context, it, expect, shared_examples, hooks, etc.

use crate::error::{codes, CompileError, ErrorContext};
use crate::interpreter::evaluate_expr;
// (see `eval_assertion_operand` below)
use crate::interpreter::{BDD_REGISTRY_CONTEXTS, BDD_REGISTRY_GROUPS, BDD_REGISTRY_SHARED};
use crate::value::*;
use simple_parser::ast::{Argument, BinOp, ClassDef, EnumDef, Expr, FunctionDef, UnaryOp};
use std::cell::RefCell;
use std::collections::HashMap;
use std::path::Path;

/// Max failure messages retained per example; further ones only bump a counter.
const BDD_FAILURE_CAP: usize = 16;

/// Every failing expect inside one example (bounded), instead of only the last.
#[derive(Clone, Debug, Default)]
pub(crate) struct BddFailures {
    msgs: Vec<String>,
    overflow: usize,
}

impl BddFailures {
    pub(crate) const fn new() -> Self {
        BddFailures { msgs: Vec::new(), overflow: 0 }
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
    pub(crate) fn summary(&self) -> Option<String> {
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
/// Upper bound on one recorded failure message. `expect(source).to_contain(..)`
/// formats the whole actual value; a 300 KB source file overflowed the test
/// runner's bounded child-output capture, which then dropped the MIDDLE of the
/// stream (including later example names/verdicts).
const MAX_BDD_FAILURE_MSG_BYTES: usize = 2000;

fn bound_bdd_failure(mut msg: String) -> String {
    if msg.len() <= MAX_BDD_FAILURE_MSG_BYTES {
        return msg;
    }
    let mut cut = MAX_BDD_FAILURE_MSG_BYTES;
    while !msg.is_char_boundary(cut) {
        cut -= 1;
    }
    let omitted = msg.len() - cut;
    msg.truncate(cut);
    msg.push_str(&format!("... [failure message truncated: {omitted} bytes omitted]"));
    msg
}

pub(crate) fn push_bdd_failure(msg: String) {
    BDD_FAILURE_MSG.with(|cell| cell.borrow_mut().push(bound_bdd_failure(msg)));
}

fn take_bdd_failure_summary() -> Option<String> {
    BDD_FAILURE_MSG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let out = slot.summary();
        slot.clear();
        out
    })
}
use std::sync::Arc;

type Enums = HashMap<String, Arc<EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<FunctionDef>>>;

// Type aliases for BDD registry types
type BddGroupsCell = RefCell<Vec<Value>>;
type BddContextsCell = RefCell<HashMap<String, Value>>;
type BddSharedCell = RefCell<HashMap<String, Value>>;

// BDD testing state (thread-local for test isolation)
// Made pub(crate) so interpreter_control.rs can access for context statement handling
/// Record a failed standalone assertion builtin (`assert_*`, `fail*`).
///
/// Inside an `it` the failure is parked in `BDD_EXPECT_FAILED` and reaped when
/// the example ends (`hard_failed` below). Outside any `it` nothing ever reads
/// that flag, so a wrong `assert_equal(y, 5)` at script top level — e.g. a
/// `///` comment doctest run as a composite file — used to exit 0 and report
/// "1 passed". These builtins win at dispatch Priority 3, before user
/// functions, so `use std.spec.*` cannot restore a checking `assert_equal`
/// either. With no harness to collect it, the failure is fatal, matching the
/// `assert` keyword. See doc/08_tracking/bug/bug_db.sdn
/// `bdd_assert_outside_it_silent_false_green_2026_10_19`.
fn record_assertion_failure(msg: String) -> Result<(), CompileError> {
    if !BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
        return Err(CompileError::semantic(format!(
            "{msg} (assertion outside an `it` block has no spec harness to record it)"
        )));
    }
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
    push_bdd_failure(msg);
    Ok(())
}

/// Final step of every `expect(..).to_*` matcher: same rule as
/// `record_assertion_failure`, for the matcher path. Inside an `it` the arm has
/// already parked its failure in `BDD_EXPECT_FAILED`; outside any `it` nothing
/// reads that flag, so a mismatch (`Bool(false)`) is fatal instead of a silent
/// exit 0. A passing matcher outside an `it` is unchanged.
pub(crate) fn finish_bdd_matcher(result: Value) -> Result<Value, CompileError> {
    if matches!(result, Value::Bool(false)) && !BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
        let msg = take_bdd_failure_summary()
            .unwrap_or_else(|| "expectation failed".to_string());
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = false);
        return Err(CompileError::semantic(format!(
            "{msg} (expectation outside an `it` block has no spec harness to record it)"
        )));
    }
    Ok(result)
}

/// End of a bare `expect <subject>` expression statement (no matcher chained).
/// The statement is over, so no matcher can still consume its expect: a
/// provisional failure this statement raised is final here. Inside an `it` it
/// becomes a hard failure of the example; outside any `it` there is no example
/// end, so it is fatal instead of a silent exit 0. A chained
/// `expect(x).to_*()` is a method call, never reaches this, and has already
/// cleared the provisional flag.
///
/// Inside an `it` the provisional used to be left for the example-end verdict,
/// which drops it whenever ANY matcher ran in the example (`BDD_MATCHER_RAN`,
/// monotonic), including one inside a called helper module, so a failing bare
/// expect mixed with a matcher reported PASS. Bugs:
/// doc/08_tracking/bug/bare_expect_statement_vacuous_2026-08-18.md,
/// spec_bare_expect_vacuous_after_imported_expect_call_2026-12-15.
pub(crate) fn finish_bare_expect_statement() -> Result<(), CompileError> {
    if !BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow()) {
        return Ok(());
    }
    // Ownership: only the `expect` this very statement just evaluated may fail
    // it. A provisional flag left standing by an earlier statement (a matcher
    // that never clears it, a failed example) belongs to a lower sequence number.
    let owned = BDD_PROVISIONAL_SEQ.with(|p| *p.borrow()) == BDD_EXPECT_SEQ.with(|e| *e.borrow());
    let inside_it = BDD_INSIDE_IT.with(|cell| *cell.borrow());
    if !owned {
        // Inside an `it` a foreign provisional is still the example-end
        // verdict's to judge; outside there is nothing that would.
        if !inside_it {
            BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = false);
            BDD_PROVISIONAL_MSG.with(|cell| *cell.borrow_mut() = None);
        }
        return Ok(());
    }
    BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = false);
    BDD_PROVISIONAL_SEQ.with(|cell| *cell.borrow_mut() = 0);
    let msg = BDD_PROVISIONAL_MSG
        .with(|cell| cell.borrow_mut().take())
        .unwrap_or_else(|| "expectation failed".to_string());
    if inside_it {
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        push_bdd_failure(msg);
        return Ok(());
    }
    Err(CompileError::semantic(format!(
        "{msg} (expectation outside an `it` block has no spec harness to record it)"
    )))
}

thread_local! {
    // Current indentation level for nested describe/context blocks
    pub(crate) static BDD_INDENT: RefCell<usize> = const { RefCell::new(0) };
    // (passed, failed) counts for current describe block
    pub(crate) static BDD_COUNTS: RefCell<(usize, usize)> = const { RefCell::new((0, 0)) };
    // (passed, failed) cumulative over the whole process. BDD_COUNTS is reset when
    // a top-level describe ends, so summary accessors imported from std.spec
    // (`get_executed_test_count`) read these through `rt_bdd_*_total` instead.
    pub(crate) static BDD_TOTALS: RefCell<(i64, i64)> = const { RefCell::new((0, 0)) };
    // Whether current "it" block has a failed expectation
    pub(crate) static BDD_EXPECT_FAILED: RefCell<bool> = const { RefCell::new(false) };
    // Whether we're currently inside an "it" block (expect should be silent)
    pub(crate) static BDD_INSIDE_IT: RefCell<bool> = const { RefCell::new(false) };
    // BDD_GROUP_STACK depth at the moment the current `it` body started.
    // Groups deeper than this were opened INSIDE the example; the legacy
    // vendored `std.spec.dsl` clears its `current_group` per example, so a
    // legacy-bound `context` at exactly this depth is "outside any group"
    // and registers top-level (its `.spl` body delegates to `describe`).
    pub(crate) static BDD_IT_GROUP_DEPTH: RefCell<Option<usize>> = const { RefCell::new(None) };
    // Whether the current "it" block called the spec library's `pending(...)`.
    // The pure-Simple runner (spec.spl `_execute_it`) reports such an example
    // as "pending" when no assertion failed; the `it` handler mirrors that
    // instead of printing a green check and counting a pass. The Simple
    // library's own `test_pending` counter is a module global the interpreter
    // cannot observe from here, so the `pending` arm raises this flag.
    pub(crate) static BDD_PENDING_IN_IT: RefCell<bool> = const { RefCell::new(false) };
    // Whether the current "it" block called the spec library's `skip(...)` in its
    // body. skip() is a declaration (a sibling of `it`); called inside an example
    // the Simple body drops it, so without this flag the example reported a pass.
    // Skip wins: the example is recorded as skipped even if a later expect fails.
    pub(crate) static BDD_SKIP_IN_IT: RefCell<bool> = const { RefCell::new(false) };
    // Whether the current "it" block's `pending(...)` reason starts with
    // `BLOCKED:` -- an environment-gated example (counted BLOCKED, never a pass).
    pub(crate) static BDD_PENDING_BLOCKED: RefCell<bool> = const { RefCell::new(false) };
    // Examples counted BLOCKED in this process (pending BLOCKED: or a failure
    // whose message starts with `precondition:`). They are recorded as skipped in
    // BDD_TEST_RESULTS and named here so the SPEC FILE VERDICT carries `blocked=`.
    pub(crate) static BDD_BLOCKED_TOTAL: RefCell<usize> = const { RefCell::new(0) };
    // Whether the active `std.spec` helper inside `it` already recorded a failure
    // into `BDD_TOTALS.1` via `rt_bdd_record_result(0)`, so the enclosing `it`
    // runner does not count the same example twice.
    pub(crate) static BDD_FAILED_RECORDED_IN_IT: RefCell<bool> = const { RefCell::new(false) };
    // Failure message from expect (for display in it block)
    pub(crate) static BDD_FAILURE_MSG: RefCell<BddFailures> = const { RefCell::new(BddFailures::new()) };
    // Provisional "hollow call" failure: a bare `expect(<call>)` whose result is
    // falsy and which has NOT yet had a matcher applied. A following `.to_*()`
    // matcher clears this (the call was checked after all); if no matcher ever
    // runs, it counts as a failure at example end. Kept separate from
    // BDD_EXPECT_FAILED so a passing matcher on a falsy call result
    // (e.g. `expect(returns_zero()).to_equal(0)`) is not falsely failed — while
    // still preserving "a passing matcher must not clear a real prior failure".
    pub(crate) static BDD_EXPECT_PROVISIONAL: RefCell<bool> = const { RefCell::new(false) };

    // Monotonic id of the `expect` currently being evaluated, and the id of the
    // expect that raised the standing provisional. `interpreter_method/mod.rs`
    // compares them so a chained matcher retracts ONLY its own expect's
    // provisional, never a genuine bare-`expect` failure raised earlier in the
    // same example (doc/08_tracking/bug/bare_expect_statement_vacuous_2026-08-18.md).
    // Declared here because the readers landed without these definitions,
    // leaving the seed crate unbuildable at 47ee75c7cf5.
    pub(crate) static BDD_EXPECT_SEQ: RefCell<usize> = const { RefCell::new(0) };
    pub(crate) static BDD_PROVISIONAL_SEQ: RefCell<usize> = const { RefCell::new(0) };

    // Message belonging to a PROVISIONAL failure only. Kept in its own slot so a
    // provisional `expect(<falsy>)` can never overwrite a REAL matcher failure
    // already recorded in BDD_FAILURE_MSG. Promoted to the reported message at
    // example end only when BDD_FAILURE_MSG is still None.
    // See doc/08_tracking/bug/spec_runner_provisional_truthy_message_clobbers_real_failure_2026-08-21.md
    pub(crate) static BDD_PROVISIONAL_MSG: RefCell<Option<String>> = const { RefCell::new(None) };

    // Set true (monotonically within an example) whenever a `.to_*()` matcher
    // runs on an expect receiver. Reset only at example start. The provisional
    // clear in interpreter_method/mod.rs proved unreliable for chained
    // `expect(falsy_call()).to_equal(x)` — provisional is re-set after the
    // matcher clears it, so a passing matcher on a falsy call result still
    // false-failed. This monotonic flag is immune to that re-set: at example
    // end a hollow-call provisional failure is suppressed iff a matcher ran.
    pub(crate) static BDD_MATCHER_RAN: RefCell<bool> = const { RefCell::new(false) };

    // Vacuity gate for `expect(<non-bool subject>)`.
    //
    // A matcher-less `expect(<subject>)` only asserts truthiness. For a BOOL
    // subject that is a real assertion. For any other subject (text, number,
    // list, object) truthiness is almost always trivially true, so the example
    // asserts NOTHING — and a tail method that exists on the subject's own type
    // (`expect(s).len()`, `expect(v).contains(x)`) reads like a matcher while
    // being none, so it stays silently green forever.
    //
    // BDD_EXPECT_NEEDS_MATCHER counts non-bool expects raised in the current
    // example; BDD_MATCHER_COUNT counts `.to_*()` matchers that actually ran.
    // Counters, not a single flag, so `expect(a).to_equal(b)` followed by a
    // vacuous `expect(c).len()` is still caught. At example end
    // needs > matchers => the example is vacuous and fails.
    pub(crate) static BDD_EXPECT_NEEDS_MATCHER: RefCell<usize> = const { RefCell::new(0) };
    pub(crate) static BDD_MATCHER_COUNT: RefCell<usize> = const { RefCell::new(0) };
    // Display text for the first unmatched non-bool subject in this example.
    pub(crate) static BDD_VACUOUS_SUBJECT: RefCell<Option<String>> = const { RefCell::new(None) };

    // TEST-010: Shared examples registry - maps name to block
    pub(crate) static BDD_SHARED_EXAMPLES: RefCell<HashMap<String, Value>> = RefCell::new(HashMap::new());

    // Context definitions registry - maps symbol name to (givens, block)
    pub(crate) static BDD_CONTEXT_DEFS: RefCell<HashMap<String, Vec<Value>>> = RefCell::new(HashMap::new());

    // before_each hooks for current context (stack of hook lists for nesting)
    pub(crate) static BDD_BEFORE_EACH: RefCell<Vec<Vec<Value>>> = RefCell::new(vec![vec![]]);

    // after_each hooks for current context (stack of hook lists for nesting)
    pub(crate) static BDD_AFTER_EACH: RefCell<Vec<Vec<Value>>> = RefCell::new(vec![vec![]]);

    // after_all hooks for the current group (stack of hook lists for nesting).
    //
    // `describe`/`context` are intercepted by THIS builtin runner, so
    // `std.spec`'s pure-Simple `describe` -- the only place that drained its
    // own `after_all_hooks` list -- never runs in interpreter mode. A spec that
    // registered `after_all` therefore parked the hook in a list nothing ever
    // read, and the hook silently never fired. Registration is mirrored here so
    // the drain happens where the group actually ends.
    pub(crate) static BDD_AFTER_ALL: RefCell<Vec<Vec<Value>>> = RefCell::new(vec![vec![]]);

    // TEST-012: Memoized lazy values (name -> (block, Option<cached_value>))
    pub(crate) static BDD_LAZY_VALUES: RefCell<HashMap<String, (Value, Option<Value>)>> = RefCell::new(HashMap::new());

    // Resource fixtures: name -> (factory_block, Option<created_resource>)
    // Resources are lazily created and automatically cleaned up after each test
    pub(crate) static BDD_RESOURCE_VALUES: RefCell<HashMap<String, (Value, Option<Value>)>> = RefCell::new(HashMap::new());

    // Stack of current ExampleGroup objects for nested describe/context
    pub(crate) static BDD_GROUP_STACK: RefCell<Vec<Value>> = const { RefCell::new(Vec::new()) };

    // Hook caches: indexed by stack depth to avoid O(n²) recomputation
    // Maps stack_depth -> flattened hooks for that depth
    static BDD_BEFORE_EACH_CACHE: RefCell<HashMap<usize, Vec<Value>>> = RefCell::new(HashMap::new());
    static BDD_AFTER_EACH_CACHE: RefCell<HashMap<usize, Vec<Value>>> = RefCell::new(HashMap::new());

    // Track ignored/skipped test names for qualified ignore prompting
    pub(crate) static BDD_IGNORED_TESTS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };

    // Track individual test results: (describe_path, test_name, passed, skipped)
    pub(crate) static BDD_TEST_RESULTS: RefCell<Vec<(String, String, bool, bool)>> = const { RefCell::new(Vec::new()) };
}

fn write_test_result_evidence(path: &Path) {
    let (passed, failed) = BDD_TEST_RESULTS.with(|cell| {
        cell.borrow()
            .iter()
            .fold((0, 0), |(passed, failed), (_, _, ok, skipped)| {
                if *skipped {
                    (passed, failed)
                } else if *ok {
                    (passed + 1, failed)
                } else {
                    (passed, failed + 1)
                }
            })
    });
    let _ = std::fs::write(path, format!("simple-bdd-v1\n{passed}\n{failed}\n"));
}

/// Record a skipped / pending / planned example that never ran: it joins the
/// result list as `skipped` (so the file verdict's `executed` and `skipped`
/// carry it) and the ignored-test list, and it never touches `BDD_COUNTS`, so
/// it can neither pass nor fail.
fn record_describe_level_skip(name: String) {
    BDD_IGNORED_TESTS.with(|cell| cell.borrow_mut().push(name.clone()));
    let desc_path = get_current_describe_path();
    record_test_result(desc_path, name, true, true);
}

/// `skip(...)` called while an `it` body runs: flag that example skipped so the
/// `it` arm records it as skipped instead of a pass. If an `expect` has
/// already failed in this example, leave `BDD_SKIP_IN_IT` unset so the failure
/// is not hidden as a skip, while still returning `true` so callers do not
/// record a separate describe-level skip.
fn mark_skip_in_example() -> bool {
    if !BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
        return false;
    }
    if !BDD_EXPECT_FAILED.with(|cell| *cell.borrow()) {
        BDD_SKIP_IN_IT.with(|cell| *cell.borrow_mut() = true);
    }
    true
}

/// RAII guard restoring `std.spec._case_depth` when leaving an in-`it`
/// `std.spec.skip(...)` call (even on errors or panics), mutating only stores
/// that already hold `_case_depth`.
#[derive(Debug)]
struct CaseDepthGuard {
    owner: Arc<str>,
    prev_owned: Option<Value>,
    prev_flat: Option<Value>,
}

impl CaseDepthGuard {
    fn enter(owner: &Arc<str>, def_name: &str) -> Option<Self> {
        if def_name != "skip" || !BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
            return None;
        }
        let prev_owned = crate::interpreter::owned_global(owner, "_case_depth");
        let prev_flat = crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().get("_case_depth").cloned());
        let current = prev_owned.as_ref().or(prev_flat.as_ref())?;
        let Value::Array(arr) = current else {
            return None;
        };
        if !arr.is_empty() {
            return None;
        }
        let pushed = Value::array(vec![Value::Int(1)]);
        if prev_owned.is_some() {
            crate::interpreter::set_owned_global(owner, "_case_depth", pushed.clone(), false);
        }
        if prev_flat.is_some() {
            crate::interpreter::MODULE_GLOBALS.with(|cell| {
                cell.borrow_mut().insert("_case_depth".to_owned(), pushed);
            });
        }
        Some(Self {
            owner: Arc::clone(owner),
            prev_owned,
            prev_flat,
        })
    }
}

impl Drop for CaseDepthGuard {
    fn drop(&mut self) {
        if let Some(prev) = self.prev_owned.take() {
            crate::interpreter::set_owned_global(&self.owner, "_case_depth", prev, false);
        }
        if let Some(prev) = self.prev_flat.take() {
            crate::interpreter::MODULE_GLOBALS.with(|cell| {
                cell.borrow_mut().insert("_case_depth".to_owned(), prev);
            });
        }
    }
}

#[derive(Debug)]
pub(crate) struct SpecDslCallGuard {
    def_name: String,
    owner: Arc<str>,
    current_test_errors_len: usize,
    test_errors_len: usize,
    test_failed: i64,
    bdd_failed_total: i64,
    case_depth_guard: Option<CaseDepthGuard>,
}

fn is_spec_outcome_dsl(name: &str) -> bool {
    matches!(name, "pending" | "pending_it" | "skip" | "skip_it" | "skip_context")
}

fn is_std_spec_owner(owner: &str) -> bool {
    let normalized = owner.replace('\\', "/").to_ascii_lowercase();
    matches!(
        normalized.as_str(),
        "lib/nogc_sync_mut/spec.spl"
            | "lib/nogc_sync_mut/spec/__init__.spl"
            | "lib/nogc_sync_mut/spec/dsl.spl"
            | "lib/gc_async_mut/spec.spl"
            | "lib/gc_async_mut/spec/__init__.spl"
            | "lib/nogc_async_mut/spec.spl"
            | "lib/nogc_async_mut/spec/__init__.spl"
            | "lib/std/src/spec/dsl.spl"
            | "lib/std/src/spec/__init__.spl"
    ) || normalized.ends_with("/lib/nogc_sync_mut/spec.spl")
        || normalized.ends_with("/lib/nogc_sync_mut/spec/__init__.spl")
        || normalized.ends_with("/lib/nogc_sync_mut/spec/dsl.spl")
        || normalized.ends_with("/lib/gc_async_mut/spec.spl")
        || normalized.ends_with("/lib/gc_async_mut/spec/__init__.spl")
        || normalized.ends_with("/lib/nogc_async_mut/spec.spl")
        || normalized.ends_with("/lib/nogc_async_mut/spec/__init__.spl")
        || normalized.ends_with("/lib/std/src/spec/dsl.spl")
        || normalized.ends_with("/lib/std/src/spec/__init__.spl")
}

fn std_spec_outcome_owner(def: &Arc<FunctionDef>) -> Option<Arc<str>> {
    if !is_spec_outcome_dsl(&def.name) {
        return None;
    }
    let ptr = Arc::as_ptr(def) as usize;
    let owner = crate::interpreter::FUNCTION_MODULE_OWNER.with(|cell| cell.borrow().get(&ptr).cloned())?;
    is_std_spec_owner(&owner).then_some(owner)
}

fn read_spec_global(owner: &Arc<str>, key: &str) -> Option<Value> {
    crate::interpreter::owned_global(owner, key)
        .or_else(|| crate::interpreter::MODULE_GLOBALS.with(|cell| cell.borrow().get(key).cloned()))
}

fn read_spec_array_info(owner: &Arc<str>, key: &str) -> (usize, Option<String>) {
    match read_spec_global(owner, key) {
        Some(Value::Array(arr)) => {
            let last = arr.last().map(|v| v.to_display_string());
            (arr.len(), last)
        }
        _ => (0, None),
    }
}

fn read_spec_int(owner: &Arc<str>, key: &str) -> i64 {
    match read_spec_global(owner, key) {
        Some(Value::Int(n)) => n,
        _ => 0,
    }
}

/// Snapshot `std.spec` error/failure counters right before dispatching a
/// resolved non-local `std.spec` `pending`/`pending_it`/`skip`/`skip_it`/
/// `skip_context` definition. Returns `None` for any user or non-spec fn.
pub(crate) fn begin_spec_dsl_def(def: &Arc<FunctionDef>) -> Option<SpecDslCallGuard> {
    let owner = std_spec_outcome_owner(def)?;
    let (current_test_errors_len, _) = read_spec_array_info(&owner, "current_test_errors");
    let (test_errors_len, _) = read_spec_array_info(&owner, "test_errors");
    let test_failed = read_spec_int(&owner, "test_failed");
    let bdd_failed_total = BDD_TOTALS.with(|cell| cell.borrow().1);
    let case_depth_guard = CaseDepthGuard::enter(&owner, &def.name);
    Some(SpecDslCallGuard {
        def_name: def.name.clone(),
        owner,
        current_test_errors_len,
        test_errors_len,
        test_failed,
        bdd_failed_total,
        case_depth_guard,
    })
}

/// Reconcile the Rust BDD harness bookkeeping with the resolved `std.spec`
/// `.spl` DSL outcome, returning `call_res` unchanged when `guard` is `None`.
pub(crate) fn finish_spec_dsl_def(
    args: &[Argument],
    guard: Option<SpecDslCallGuard>,
    call_res: Result<Value, CompileError>,
) -> Result<Value, CompileError> {
    let Some(mut before) = guard else {
        return call_res;
    };
    drop(before.case_depth_guard.take());
    let val = call_res?;
    let (after_case_errs, last_case_err) = read_spec_array_info(&before.owner, "current_test_errors");
    let (after_suite_errs, last_suite_err) = read_spec_array_info(&before.owner, "test_errors");
    let after_test_failed = read_spec_int(&before.owner, "test_failed");
    let after_bdd_failed_total = BDD_TOTALS.with(|cell| cell.borrow().1);

    let rejected = after_case_errs > before.current_test_errors_len
        || after_suite_errs > before.test_errors_len
        || after_test_failed > before.test_failed
        || after_bdd_failed_total > before.bdd_failed_total;

    if rejected {
        let dsl_name = &before.def_name;
        let msg = if after_case_errs > before.current_test_errors_len {
            last_case_err
        } else if after_suite_errs > before.test_errors_len {
            last_suite_err
        } else {
            None
        }
        .unwrap_or_else(|| format!("{dsl_name} rejected by active safety profile"));

        if BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
            BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
            push_bdd_failure(msg);
            if after_bdd_failed_total > before.bdd_failed_total {
                BDD_FAILED_RECORDED_IN_IT.with(|cell| *cell.borrow_mut() = true);
            }
        } else if BDD_INDENT.with(|cell| *cell.borrow()) > 0 {
            let desc_path = get_current_describe_path();
            let name_str = extract_desc_str(args, "unnamed");
            let indent = BDD_INDENT.with(|cell| *cell.borrow());
            let indent_str = "  ".repeat(indent);
            println!("{}\x1b[31m✗ {}\x1b[0m", indent_str, name_str);
            println!("{}  \x1b[31m{}\x1b[0m", indent_str, msg);
            BDD_COUNTS.with(|cell| cell.borrow_mut().1 += 1);
            if after_bdd_failed_total == before.bdd_failed_total {
                BDD_TOTALS.with(|cell| cell.borrow_mut().1 += 1);
            }
            record_test_result(desc_path, name_str, false, false);
        }
        return Ok(val);
    }

    if matches!(before.def_name.as_str(), "pending" | "pending_it") {
        if BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
            BDD_PENDING_IN_IT.with(|cell| *cell.borrow_mut() = true);
            if extract_desc_str(args, "").trim_start().starts_with("BLOCKED:") {
                BDD_PENDING_BLOCKED.with(|cell| *cell.borrow_mut() = true);
            }
        } else if BDD_INDENT.with(|cell| *cell.borrow()) > 0 {
            record_describe_level_skip(extract_desc_str(args, "unnamed"));
        }
    } else if !mark_skip_in_example() && BDD_INDENT.with(|cell| *cell.borrow()) > 0 {
        record_describe_level_skip(extract_desc_str(args, "unnamed"));
    }

    Ok(val)
}

/// Record an example executed OUTSIDE the tree-walk interpreter (a spec run
/// on the JIT through the rt_bdd_* runtime), so the file verdict and the
/// `SIMPLE_TEST_RESULT_FILE` evidence count it exactly like an interpreted one.
pub fn record_external_test_result(describe_path: String, test_name: String, passed: bool, skipped: bool) {
    record_test_result(describe_path, test_name, passed, skipped);
}

fn record_test_result(describe_path: String, test_name: String, passed: bool, skipped: bool) {
    BDD_TEST_RESULTS.with(|cell| cell.borrow_mut().push((describe_path, test_name, passed, skipped)));
    if let Ok(path) = std::env::var("SIMPLE_TEST_RESULT_FILE") {
        if !path.is_empty() {
            write_test_result_evidence(Path::new(&path));
        }
    }
}

/// Create an ExampleGroup Value object
fn create_example_group(description: String, parent: Option<Value>) -> Value {
    let mut fields = HashMap::new();
    fields.insert("description".to_string(), Value::text(description));
    fields.insert(
        "parent".to_string(),
        match parent {
            Some(p) => Value::Enum {
                enum_name: "Option".to_string(),
                variant: "Some".to_string(),
                payload: Some(Box::new(p)),
            },
            None => Value::Enum {
                enum_name: "Option".to_string(),
                variant: "None".to_string(),
                payload: None,
            },
        },
    );
    fields.insert("children".to_string(), Value::array(Vec::new()));
    fields.insert("test_examples".to_string(), Value::array(Vec::new()));
    fields.insert("hooks".to_string(), Value::array(Vec::new()));

    Value::Object {
        class: "ExampleGroup".to_string(),
        fields: Arc::new(fields),
    }
}

/// Create an Example Value object
fn create_example(description: String, block: Value, resource_limits: Option<Value>) -> Value {
    let mut fields = HashMap::new();
    fields.insert("description".to_string(), Value::text(description));
    fields.insert("block".to_string(), block);
    fields.insert("is_skipped".to_string(), Value::Bool(false));
    fields.insert("tags".to_string(), Value::array(Vec::new()));
    fields.insert(
        "timeout_seconds".to_string(),
        Value::Enum {
            enum_name: "Option".to_string(),
            variant: "None".to_string(),
            payload: None,
        },
    );
    fields.insert(
        "resource_limits".to_string(),
        match resource_limits {
            Some(limits) => Value::Enum {
                enum_name: "Option".to_string(),
                variant: "Some".to_string(),
                payload: Some(Box::new(limits)),
            },
            None => Value::Enum {
                enum_name: "Option".to_string(),
                variant: "None".to_string(),
                payload: None,
            },
        },
    );

    Value::Object {
        class: "Example".to_string(),
        fields: Arc::new(fields),
    }
}

/// Add an example to the current group
fn add_example_to_current_group(example: Value) {
    BDD_GROUP_STACK.with(|cell| {
        let mut stack = cell.borrow_mut();
        if let Some(Value::Object { fields, .. }) = stack.last_mut() {
            if let Some(Value::Array(examples)) = Arc::make_mut(fields).get_mut("test_examples") {
                Arc::make_mut(examples).push(example);
            }
        }
    });
}

/// Add a child group to the current group
fn add_child_to_current_group(child: &Value) {
    BDD_GROUP_STACK.with(|cell| {
        let mut stack = cell.borrow_mut();
        if let Some(Value::Object { fields, .. }) = stack.last_mut() {
            if let Some(Value::Array(children)) = Arc::make_mut(fields).get_mut("children") {
                Arc::make_mut(children).push(child.clone());
            }
        }
    });
}

/// Add a hook to the current group
fn add_hook_to_current_group(hook: Value) {
    BDD_GROUP_STACK.with(|cell| {
        let mut stack = cell.borrow_mut();
        if let Some(Value::Object { fields, .. }) = stack.last_mut() {
            if let Some(Value::Array(hooks)) = Arc::make_mut(fields).get_mut("hooks") {
                Arc::make_mut(hooks).push(hook);
            }
        }
    });
}

/// Update the last child in the current group's children array with a fully-built version
fn update_last_child_in_current_group(updated_child: &Value) {
    BDD_GROUP_STACK.with(|cell| {
        let mut stack = cell.borrow_mut();
        if let Some(Value::Object { fields, .. }) = stack.last_mut() {
            if let Some(Value::Array(children)) = Arc::make_mut(fields).get_mut("children") {
                let vec = Arc::make_mut(children);
                if !vec.is_empty() {
                    let last_idx = vec.len() - 1;
                    vec[last_idx] = updated_child.clone();
                }
            }
        }
    });
}

/// Get the current describe/context path from the group stack
fn get_current_describe_path() -> String {
    BDD_GROUP_STACK.with(|cell| {
        let stack = cell.borrow();
        let mut parts = Vec::new();
        for group in stack.iter() {
            if let Value::Object { fields, .. } = group {
                if let Some(Value::Str(desc)) = fields.get("description") {
                    parts.push(desc.as_ref().clone());
                }
            }
        }
        parts.join(" > ")
    })
}

/// Invalidate hook caches (called when hooks are added or when entering/exiting contexts)
fn invalidate_hook_caches() {
    BDD_BEFORE_EACH_CACHE.with(|cell| cell.borrow_mut().clear());
    BDD_AFTER_EACH_CACHE.with(|cell| cell.borrow_mut().clear());
}

/// Get before_each hooks with caching (O(1) after first call per nesting level)
fn get_before_each_hooks_cached() -> Vec<Value> {
    BDD_BEFORE_EACH.with(|hooks_cell| {
        let hooks_stack = hooks_cell.borrow();
        let depth = hooks_stack.len();

        BDD_BEFORE_EACH_CACHE.with(|cache_cell| {
            let mut cache = cache_cell.borrow_mut();

            // Check cache first
            if let Some(cached) = cache.get(&depth) {
                return cached.clone();
            }

            // Not cached - compute and store
            let flattened: Vec<Value> = hooks_stack.iter().flat_map(|level| level.clone()).collect();

            cache.insert(depth, flattened.clone());
            flattened
        })
    })
}

/// Get after_each hooks with caching (O(1) after first call per nesting level)
fn get_after_each_hooks_cached() -> Vec<Value> {
    BDD_AFTER_EACH.with(|hooks_cell| {
        let hooks_stack = hooks_cell.borrow();
        let depth = hooks_stack.len();

        BDD_AFTER_EACH_CACHE.with(|cache_cell| {
            let mut cache = cache_cell.borrow_mut();

            // Check cache first
            if let Some(cached) = cache.get(&depth) {
                return cached.clone();
            }

            // Not cached - compute and store (reverse for after hooks)
            let flattened: Vec<Value> = hooks_stack.iter().rev().flat_map(|level| level.clone()).collect();

            cache.insert(depth, flattened.clone());
            flattened
        })
    })
}

/// Build a helpful failure message for expect by inspecting the expression
fn build_expect_failure_message(
    expr: &Expr,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> String {
    match expr {
        Expr::Binary { left, op, right } => {
            // Evaluate left and right sides to show actual values
            let left_val = evaluate_expr(left, env, functions, classes, enums, impl_methods)
                .map(|v| format_value_for_message(&v))
                .unwrap_or_else(|_| "?".to_string());
            let right_val = evaluate_expr(right, env, functions, classes, enums, impl_methods)
                .map(|v| format_value_for_message(&v))
                .unwrap_or_else(|_| "?".to_string());

            match op {
                BinOp::Eq => format!("expected {} to equal {}", left_val, right_val),
                BinOp::NotEq => format!("expected {} to not equal {}", left_val, right_val),
                BinOp::Lt => format!("expected {} < {}", left_val, right_val),
                BinOp::LtEq => format!("expected {} <= {}", left_val, right_val),
                BinOp::Gt => format!("expected {} > {}", left_val, right_val),
                BinOp::GtEq => format!("expected {} >= {}", left_val, right_val),
                _ => "expected expression to be true, got false".to_string(),
            }
        }
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => {
            let val = evaluate_expr(operand, env, functions, classes, enums, impl_methods)
                .map(|v| format_value_for_message(&v))
                .unwrap_or_else(|_| "?".to_string());
            format!("expected {} to be falsy", val)
        }
        Expr::Identifier(name) => {
            let val = env
                .get(name)
                .map(format_value_for_message)
                .unwrap_or_else(|| "undefined".to_string());
            format!("expected {} ({}) to be truthy", name, val)
        }
        _ => "expected true, got false".to_string(),
    }
}

/// Format a value for display in error messages
fn format_value_for_message(val: &Value) -> String {
    match val {
        Value::Int(n) => n.to_string(),
        Value::Float(f) => format_f64_display(*f),
        Value::Bool(b) => b.to_string(),
        Value::Str(s) => format!("\"{}\"", s),
        Value::Nil => "nil".to_string(),
        Value::Array(items) => {
            let items_str: Vec<String> = items.iter().map(format_value_for_message).collect();
            format!("[{}]", items_str.join(", "))
        }
        _ => format!("{:?}", val),
    }
}

/// Execute a block value (lambda or block closure)
pub(crate) fn exec_block_value(
    block: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use super::block_execution::exec_block_closure;
    use super::core::exec_lambda;

    match block {
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            let mut captured_clone = Env::clone(&captured);
            localize_bdd_return(exec_lambda(
                &params,
                &body,
                &[],
                env,
                &mut captured_clone,
                functions,
                classes,
                enums,
                impl_methods,
            ))
        }
        Value::BlockClosure { nodes, env: captured } => {
            let captured_clone = Env::clone(&captured);
            let _closure_origin =
                crate::interpreter::interpreter_module::ClosureOriginGuard::enter_closure(&captured);
            localize_bdd_return(exec_block_closure(
                &nodes,
                &captured_clone,
                functions,
                classes,
                enums,
                impl_methods,
            ))
        }
        // A pending example (`it "x"` with no body) legitimately has a Nil body.
        Value::Nil => Ok(Value::Nil),
        other => Err(CompileError::semantic(format!(
            "BDD block expected a block or lambda, got {}; the body was not executed. \
             This is usually a named argument (e.g. `tag:`) occupying the block position.",
            value_kind_name(&other)
        ))),
    }
}

fn localize_bdd_return(result: Result<Value, CompileError>) -> Result<Value, CompileError> {
    match result {
        Err(CompileError::BlockReturn(value)) => Ok(value),
        // A `return` inside a match/if-expression arm of a BDD body travels as ArmReturn
        // (interp_return_in_match_expr_swallowed_2026-06-30); it ends
        // this example only and must not surface as "try: early return".
        Err(CompileError::ArmReturn(value)) => Ok(*value),
        other => other,
    }
}

/// Execute a BDD block against the example environment itself.
///
/// Ordinary BDD bodies run from a captured snapshot so their local writes are
/// isolated. A hook and its example must also share one current environment:
/// before_each writes need to be visible to the body, and after_each writes to
/// enclosing captures need to be available to the next example. The caller
/// controls isolation by choosing when to copy dirty names back.
fn exec_bdd_block_into(
    block: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use super::block_execution::exec_block_closure_into;
    use crate::interpreter::interpreter_module::ClosureOriginGuard;

    // These fast paths run the block against the example env, not through
    // exec_lambda / exec_block_value, so the body's lexical origin is entered
    // here (test_private_access_closure_attribution_2026-11-14): a test block
    // handed to `it` by a src helper is still the test's code.
    match block {
        Value::Lambda {
            params,
            body,
            env: captured,
        } => {
            if params.is_empty() && params.return_type().is_none() {
                if let Expr::DoBlock(nodes) = body.as_ref() {
                    let _closure_origin = ClosureOriginGuard::enter_closure(&captured);
                    return localize_bdd_return(exec_block_closure_into(
                        nodes,
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    ));
                }
            }
            exec_block_value(
                Value::Lambda {
                    params,
                    body,
                    env: captured,
                },
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )
        }
        Value::BlockClosure { nodes, env: captured } => {
            let _closure_origin = ClosureOriginGuard::enter_closure(&captured);
            localize_bdd_return(exec_block_closure_into(
                &nodes,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            ))
        }
        other => exec_block_value(other, env, functions, classes, enums, impl_methods),
    }
}

/// Short type name for a Value, for diagnostics.
fn value_kind_name(v: &Value) -> &'static str {
    match v {
        Value::Nil => "nil",
        Value::Bool(_) => "bool",
        Value::Int(_) => "int",
        Value::Float(_) => "float",
        Value::Str(_) => "text",
        Value::Symbol(_) => "symbol",
        Value::Array(_) => "array",
        Value::Lambda { .. } => "lambda",
        Value::BlockClosure { .. } => "block",
        _ => "value",
    }
}

/// Index of the block argument for a BDD keyword.
///
/// The block is always the LAST positional (unnamed, unlabelled) argument.
/// Selecting by hard-coded index 1 meant a named argument such as
/// `tag: ["only-compiled"]` occupied the block slot and the tag array was
/// executed as the body -- silently deleting it.
/// Falls back to 1 when there is no trailing positional past the description,
/// so a description-only call keeps relying on `eval_arg`'s out-of-range Nil.
fn trailing_block_index(args: &[Argument]) -> usize {
    for (i, arg) in args.iter().enumerate().rev() {
        if arg.name.is_none() && arg.label.is_none() {
            return if i >= 1 { i } else { 1 };
        }
    }
    1
}

/// Extract the description string from the first argument of an `it`/`describe`/`context` call
/// without evaluating FString interpolations.  `{expr}` and `{expr:spec}` parts are
/// reconstructed as literal text so that strings like `"encodes {a:1} as bytes"` are
/// preserved verbatim instead of crashing with "variable `a` not found".
/// Trust `.?`'s own presence decision instead of re-testing the payload's
/// truthiness. `expr.?` (`Expr::ExistsCheck`) already evaluates to "the
/// unwrapped value if present, `Value::Nil` if absent" -- feeding that value
/// back through generic `Value::truthy()` re-decides presence a second time,
/// this time from the *payload's* truthiness, and wrongly rejects
/// `Some(0)`/`Some(false)`/etc. Mirrors N2's `is_condition_present`
/// (interpreter_control.rs, if/elif/while/match-guard sites; see
/// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md)
/// applied here to the standalone `assert_true`/`assert_false` BDD builtins,
/// whose sole argument expression may itself be `expr.?`.
fn is_condition_present(condition_expr: Option<&Expr>, val: &Value) -> bool {
    if matches!(condition_expr, Some(Expr::ExistsCheck(_))) {
        !matches!(val, Value::Nil)
    } else {
        val.truthy()
    }
}

fn extract_desc_str(args: &[Argument], default: &str) -> String {
    use simple_parser::ast::{Expr, FStringPart};
    let Some(arg) = args.first() else {
        return default.to_string();
    };
    match &arg.value {
        // Plain string literal — use as-is
        Expr::String(s) => s.clone(),
        // FString — rebuild from parts, treating expression slots as literal text
        Expr::FString { parts, .. } => {
            let mut out = String::new();
            for part in parts {
                match part {
                    FStringPart::Literal(lit) => out.push_str(lit),
                    FStringPart::Expr(e) => {
                        out.push('{');
                        out.push_str(&expr_to_text(e));
                        out.push('}');
                    }
                    FStringPart::DebugExpr(e) => {
                        out.push('{');
                        out.push_str(&expr_to_text(e));
                        out.push_str(":?}");
                    }
                }
            }
            out
        }
        // Anything else — fall back to default (caller will use eval_arg for non-string args)
        _ => default.to_string(),
    }
}

/// Best-effort reconstruction of a simple expression as source text.
/// Used only to render FString interpolation slots in description strings.
fn expr_to_text(expr: &simple_parser::ast::Expr) -> String {
    use simple_parser::ast::Expr;
    match expr {
        Expr::Identifier(name) => name.clone(),
        Expr::Integer(n) => n.to_string(),
        Expr::Float(f) => f.to_string(),
        Expr::String(s) => format!("\"{}\"", s),
        Expr::FieldAccess { receiver, field } => format!("{}.{}", expr_to_text(receiver), field),
        Expr::Index { receiver, index } => format!("{}[{}]", expr_to_text(receiver), expr_to_text(index)),
        _ => "...".to_string(),
    }
}

#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn eval_arg(
    args: &[Argument],
    index: usize,
    default: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    use super::super::handle_method_call_with_self_update;

    if let Some(arg) = args.get(index) {
        // Handle method calls with self-update (e.g., m.call("method", []))
        // This ensures mutations from 'me' methods are persisted back to the environment
        let (value, update) =
            handle_method_call_with_self_update(&arg.value, env, functions, classes, enums, impl_methods)?;
        if let Some((obj_name, new_self)) = update {
            env.insert(obj_name, new_self);
        }
        Ok(value)
    } else {
        Ok(default)
    }
}

/// The value of an operand that sits in an ASSERTION position (an `expect(...)`
/// subject, or either side of a comparison inside one).
///
/// Identical to the `evaluate_expr` result except for `expr.?` (`Expr::ExistsCheck`).
/// The parser documents `.?` as "existence check — is present/non-empty",
/// returning a bool (`simple_parser::token`, `TokenKind::DotQuestion`), but the
/// evaluator deliberately yields the PRESENT PAYLOAD (or `Value::Nil` when
/// absent) so that `if val v = opt.?:` can bind it; condition sites recover the
/// boolean through `is_condition_present`. An assertion is a VALUE position, so
/// it never went through that recovery and silently asserted on the payload:
///
///   expect(dict.get("missing").?).to_equal(false)  // compared nil vs false -> FAIL
///   expect(err.? == true).to_equal(true)           // compared "Empty input" vs true -> FAIL
///
/// Both report the opposite of the presence the author asked about. Collapsing
/// `.?` to its documented bool contract here restores the intended meaning
/// without touching the payload-binding contract at condition/let-pattern sites.
/// See doc/08_tracking/bug/sspec_test_path_value_semantics_divergence_2026-07-20.md.
/// Applied to an ALREADY-EVALUATED operand so the caller evaluates it once.
fn collapse_assertion_operand(expr: &Expr, value: &Value) -> Value {
    if matches!(expr, Expr::ExistsCheck(_)) {
        return Value::Bool(!matches!(value, Value::Nil));
    }
    value.clone()
}

/// `left <op> right` over ALREADY-EVALUATED operands, through the standard
/// binary evaluator so comparison semantics (unsigned, mixed int/float, text,
/// `__eq__`/`__lt__`) stay identical to `simple run`. The values are bound to
/// NUL-prefixed temporaries no source name can spell — the same pattern as the
/// compound field-setter path in interpreter/node_exec.rs — and removed before
/// the result is propagated, so no operand expression is ever re-evaluated.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_cmp_on_values(
    op: BinOp,
    left: Value,
    right: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let lhs_temp = "\u{0}expect_cmp_lhs".to_string();
    let rhs_temp = "\u{0}expect_cmp_rhs".to_string();
    env.insert(lhs_temp.clone(), left);
    env.insert(rhs_temp.clone(), right);
    let binary = Expr::Binary {
        op,
        left: Box::new(Expr::Identifier(lhs_temp.clone())),
        right: Box::new(Expr::Identifier(rhs_temp.clone())),
    };
    let result = evaluate_expr(&binary, env, functions, classes, enums, impl_methods);
    env.remove(&lhs_temp);
    env.remove(&rhs_temp);
    result
}

/// Every name `eval_bdd_builtin` intercepts. Kept beside the match so the
/// caller-shadowing gate in `evaluate_call` (a module's own same-named
/// function beats the DSL) stays a cheap set probe on the call hot path;
/// `bdd_dsl_names_cover_builtin_arms` pins the two together.
const BDD_DSL_NAMES: &[&str] = &[
    "describe", "context", "feature", "scenario", "it", "slow_it", "limited_it", "step", "planned",
    "pending", "pending_it", "ignore_it", "skip", "skip_it", "skip_context", "expect", "shared_examples",
    "it_behaves_like", "include_examples", "after_all", "before_all", "before_each", "after_each", "context_def",
    "given_lazy", "given", "let_lazy", "get_let", "has_let", "resource", "get_resource", "has_resource",
    "cleanup_resource", "cleanup_all_resources", "be_true", "be_false", "contain", "include", "eq",
    "GreaterThan", "to_be_greater_than", "LessThan", "to_be_less_than", "to_equal", "to_be", "to_contain",
    "to_include", "be_close_to", "assert_true", "assert_false", "assert_nil", "assert_not_nil", "assert_equal",
    "assert_eq", "assert_not_equal", "assert_ne", "assert_contains", "fail", "fail_assertion", "fail_test",
    "__bdd_register_group", "__bdd_get_all_groups", "__bdd_clear_groups", "__bdd_register_context",
    "__bdd_get_context", "__bdd_clear_contexts", "__bdd_register_shared_examples",
    "__bdd_get_shared_examples", "__bdd_clear_shared_examples", "__bdd_reset_registry", "spec_catch_panic",
];

pub(crate) fn is_bdd_dsl_name(name: &str) -> bool {
    static SET: std::sync::OnceLock<std::collections::HashSet<&'static str>> = std::sync::OnceLock::new();
    SET.get_or_init(|| BDD_DSL_NAMES.iter().copied().collect()).contains(name)
}

/// True for a module of the spec framework itself (`std.spec`: a
/// `src/lib/**/spec.spl` facade or anything under `src/lib/**/spec/`). Its
/// wrappers (`test`, `example`, `specify`, `skip_on_*`) declare DSL words AND
/// call `it`/`describe` expecting the DSL, so the caller-shadowing gate must
/// not apply to it.
pub(crate) fn is_spec_framework_owner(owner: &str) -> bool {
    let owner = format!("/{}", owner.replace('\\', "/"));
    is_std_spec_owner(&owner)
        || (owner.contains("/lib/") && (owner.ends_with("/spec.spl") || owner.contains("/spec/")))
}

/// Whether the calling module explicitly imports `name` from the legacy
/// vendored `std.spec.dsl` module (`src/compiler_rust/lib/std/src/spec/dsl.spl`).
///
/// A spec unit-testing that module binds `pending`/`ignore_it` to its `.spl`
/// bodies, which read the module's own `current_group` variable. The builtin
/// `describe`/`context` arms keep the group in the Rust harness instead, so
/// the `.spl` bodies panic ("must be called within a describe or context
/// block") inside a group the builtin created, and the pending example never
/// reaches the registry the builtin populates (the vendored `registry.spl`
/// delegates to it through `__bdd_register_group`). The `pending`/`ignore_it`
/// arms below answer legacy-bound calls natively so the example lands in the
/// same harness registry. Bug:
/// seed spec dsl module-state split (test/01_unit/spec/dsl_spec.spl, declared
/// 29 vs executed 14).
fn caller_binds_legacy_vendored_dsl(name: &str) -> bool {
    let caller = super::lexical_caller_owner();
    crate::interpreter::owner_bindings(&caller)
        .and_then(|bindings| bindings.get(name).map(std::borrow::Cow::into_owned))
        .is_some_and(|(owner, _)| owner.replace('\\', "/").ends_with("/compiler_rust/lib/std/src/spec/dsl.spl"))
}

/// Mirror a lifecycle hook into the current bridged group's `hooks` field as
/// a `Hook.<variant>(block)` value, so the vendored `std.spec.registry`
/// accessors (`get_before_each_hooks` and siblings) see the hooks the
/// builtin harness recorded in its Rust-side stacks. Only for calls bound to
/// the legacy vendored `std.spec.dsl` (see `caller_binds_legacy_vendored_dsl`).
fn mirror_hook_into_current_group(variant: &str, block: &Value) {
    BDD_GROUP_STACK.with(|cell| {
        let mut stack = cell.borrow_mut();
        if let Some(Value::Object { fields, .. }) = stack.last_mut() {
            if let Some(Value::Array(hooks)) = Arc::make_mut(fields).get_mut("hooks") {
                Arc::make_mut(hooks).push(Value::Enum {
                    enum_name: "Hook".to_string(),
                    variant: variant.to_string(),
                    payload: Some(Box::new(block.clone())),
                });
            }
        }
    });
}

/// Register a never-run example (pending/ignored) in the builtin harness's
/// current group, mirroring what the vendored `std.spec.dsl` body would have
/// added through `group.add_example`. Returns `None` (fall through to the
/// historical paths) when no builtin group is open.
fn register_legacy_dsl_example(
    args: &[Argument],
    mark: impl Fn(&mut HashMap<String, Value>),
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    if BDD_GROUP_STACK.with(|cell| cell.borrow().is_empty()) || args.len() < 2 {
        return Ok(None);
    }
    let name_str = extract_desc_str(args, "unnamed");
    let block = eval_arg(
        args,
        trailing_block_index(args),
        Value::Nil,
        env,
        functions,
        classes,
        enums,
        impl_methods,
    )?;
    let mut example = create_example(name_str, block, None);
    if let Value::Object { fields, .. } = &mut example {
        mark(Arc::make_mut(fields));
    }
    add_example_to_current_group(example);
    Ok(Some(Value::Nil))
}

pub(super) fn eval_bdd_builtin(
    name: &str,
    args: &[Argument],
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Option<Value>, CompileError> {
    match name {
        "describe" | "context" | "feature" | "scenario" => {
            // Use extract_desc_str for string/fstring literals to avoid FString interpolation
            // errors on description text.  For non-literal first args (e.g. Symbol for
            // `with_context`), fall back to eval_arg.
            let (name_str, ctx_def_blocks) = {
                use simple_parser::ast::Expr;
                let is_literal = args
                    .first()
                    .map_or(false, |a| matches!(a.value, Expr::String(_) | Expr::FString { .. }));
                if is_literal {
                    (extract_desc_str(args, "unnamed"), None)
                } else {
                    let first_arg = eval_arg(
                        args,
                        0,
                        Value::text("unnamed".to_string()),
                        env,
                        functions,
                        classes,
                        enums,
                        impl_methods,
                    )?;
                    match &first_arg {
                        Value::Symbol(ctx_name) => {
                            let blocks = BDD_CONTEXT_DEFS.with(|cell| cell.borrow().get(ctx_name).cloned());
                            (format!("with {}", ctx_name), blocks)
                        }
                        Value::Str(s) => (s.as_ref().clone(), None),
                        _ => ("unnamed".to_string(), None),
                    }
                }
            };

            let block = eval_arg(
                args,
                trailing_block_index(args),
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;

            let indent = BDD_INDENT.with(|cell| *cell.borrow());
            let indent_str = "  ".repeat(indent);

            println!("{}{}", indent_str, name_str);

            // Create ExampleGroup object
            // - `describe` and `feature` always create a top-level group (no parent)
            // - `context` and `scenario` create a child of the current group (if there is one)
            // - a legacy-vendored-dsl `context` outside any group delegates to
            //   `describe` in the `.spl` body, i.e. it registers a top-level
            //   group; mirror that or the group never reaches the registry.
            //   "Outside any group" is measured against the group depth at
            //   `it` entry: the vendored `.spl` state is cleared per example,
            //   so only groups opened INSIDE the example count.
            let legacy_context_outside_group = name == "context"
                && caller_binds_legacy_vendored_dsl(name)
                && {
                    let depth = BDD_GROUP_STACK.with(|cell| cell.borrow().len());
                    let it_depth = BDD_INSIDE_IT
                        .with(|cell| *cell.borrow())
                        .then(|| BDD_IT_GROUP_DEPTH.with(|cell| *cell.borrow()))
                        .flatten();
                    match it_depth {
                        Some(entry_depth) => depth <= entry_depth,
                        None => depth == 0,
                    }
                };
            let is_describe = name == "describe" || name == "feature" || legacy_context_outside_group;
            let parent = if is_describe {
                None // describe always creates top-level group
            } else {
                BDD_GROUP_STACK.with(|cell| cell.borrow().last().cloned())
            };
            let group = create_example_group(name_str.clone(), parent.clone());

            // If context with a parent, add this as a child
            if !is_describe && parent.is_some() {
                add_child_to_current_group(&group);
            }

            // Push group onto stack
            BDD_GROUP_STACK.with(|cell| cell.borrow_mut().push(group));

            BDD_INDENT.with(|cell| *cell.borrow_mut() += 1);
            BDD_BEFORE_EACH.with(|cell| cell.borrow_mut().push(vec![]));
            BDD_AFTER_EACH.with(|cell| cell.borrow_mut().push(vec![]));
            BDD_AFTER_ALL.with(|cell| cell.borrow_mut().push(vec![]));
            // Invalidate hook cache when entering new context
            invalidate_hook_caches();

            if let Some(ctx_blocks) = ctx_def_blocks {
                for ctx_block in ctx_blocks {
                    exec_block_value(ctx_block, env, functions, classes, enums, impl_methods)?;
                }
            }

            let result = exec_block_value(block, env, functions, classes, enums, impl_methods);

            // Drain this group's `after_all` hooks: the body (and therefore
            // every example in it, which this runner executes eagerly) has
            // finished, and the group has not been popped yet. Hooks run in
            // registration order. A hook failure must not mask a body failure,
            // so the body's result is kept and a hook error only surfaces when
            // the body succeeded.
            let after_all_hooks = BDD_AFTER_ALL.with(|cell| cell.borrow_mut().pop().unwrap_or_default());
            let mut hook_err = None;
            for hook in after_all_hooks {
                if let Err(e) = exec_block_value(hook, env, functions, classes, enums, impl_methods) {
                    if hook_err.is_none() {
                        hook_err = Some(e);
                    }
                }
            }
            let result = match (result, hook_err) {
                (Ok(v), None) => Ok(v),
                (Ok(_), Some(e)) => Err(e),
                (err, _) => err,
            };

            BDD_BEFORE_EACH.with(|cell| cell.borrow_mut().pop());
            BDD_AFTER_EACH.with(|cell| cell.borrow_mut().pop());
            // Invalidate hook cache when exiting context
            invalidate_hook_caches();
            BDD_INDENT.with(|cell| *cell.borrow_mut() -= 1);

            // Pop finished group from stack
            let finished_group = BDD_GROUP_STACK.with(|cell| cell.borrow_mut().pop());

            // If this was a context with a parent, update the parent's child reference
            // with the fully-built child (including its own children)
            if !is_describe && parent.is_some() {
                if let Some(child) = &finished_group {
                    update_last_child_in_current_group(child);
                }
            }

            // Register group to the registry if it's a describe block
            if is_describe {
                if let Some(group) = finished_group {
                    BDD_REGISTRY_GROUPS.with(|cell: &BddGroupsCell| {
                        cell.borrow_mut().push(group);
                    });
                }
            }

            if indent == 0 {
                BDD_LAZY_VALUES.with(|cell| cell.borrow_mut().clear());

                // Skip summary in list mode
                let test_mode = std::env::var("SIMPLE_TEST_MODE").unwrap_or_default();
                let list_mode = test_mode == "list";

                if !list_mode {
                    let (passed, failed) = BDD_COUNTS.with(|cell| {
                        let counts = cell.borrow();
                        (counts.0, counts.1)
                    });
                    let total = passed + failed;
                    println!();
                    if failed == 0 {
                        println!(
                            "\x1b[32m{} example{}, 0 failures\x1b[0m",
                            total,
                            if total == 1 { "" } else { "s" }
                        );
                    } else {
                        println!(
                            "\x1b[31m{} example{}, {} failure{}\x1b[0m",
                            total,
                            if total == 1 { "" } else { "s" },
                            failed,
                            if failed == 1 { "" } else { "s" }
                        );
                    }
                }
                BDD_COUNTS.with(|cell| *cell.borrow_mut() = (0, 0));
            }

            Ok(Some(result?))
        }
        "it" | "slow_it" | "limited_it" => {
            let keyword = name;
            // Use extract_desc_str to avoid evaluating FString interpolations in the test
            // description (e.g. `it "encodes {a:1} as bytes"` must not crash on `a`).
            let name_str = extract_desc_str(args, "unnamed");
            if simple_parser::test_analyzer::has_skip_tag(args) {
                if simple_runtime::value::bdd_sffi::skip_tag_rejected() {
                    println!("  {name_str} FAILED (skip tag requires a tracked reason under critical)");
                    BDD_COUNTS.with(|cell| cell.borrow_mut().1 += 1);
                    record_test_result(get_current_describe_path(), name_str, false, false);
                } else {
                    println!("  {name_str} (skipped)");
                    record_describe_level_skip(name_str);
                }
                return Ok(Some(Value::Nil));
            }
            // For limited_it, extract named resource_limits argument
            let mut resource_limits = None;
            let mut block_index = trailing_block_index(args);
            if keyword == "limited_it" {
                // Look for named "resource_limits" argument
                for (i, arg) in args.iter().enumerate() {
                    if arg.name.as_deref() == Some("resource_limits") || arg.label.as_deref() == Some("resource_limits")
                    {
                        let limits_val = eval_arg(args, i, Value::Nil, env, functions, classes, enums, impl_methods)?;
                        resource_limits = Some(limits_val);
                        // Block is the last argument
                        block_index = args.len() - 1;
                        break;
                    }
                }
            }
            let block = eval_arg(
                args,
                block_index,
                Value::Nil,
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;

            // Create and register Example object with current group
            let example = create_example(name_str.clone(), block.clone(), resource_limits);
            add_example_to_current_group(example);

            BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = false);
            BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = false);
            BDD_MATCHER_RAN.with(|cell| *cell.borrow_mut() = false);
            BDD_EXPECT_NEEDS_MATCHER.with(|cell| *cell.borrow_mut() = 0);
            BDD_MATCHER_COUNT.with(|cell| *cell.borrow_mut() = 0);
            BDD_VACUOUS_SUBJECT.with(|cell| *cell.borrow_mut() = None);
            BDD_FAILURE_MSG.with(|cell| cell.borrow_mut().clear());
            BDD_PROVISIONAL_MSG.with(|cell| *cell.borrow_mut() = None);
            BDD_FAILED_RECORDED_IN_IT.with(|cell| *cell.borrow_mut() = false);
            BDD_PENDING_IN_IT.with(|cell| *cell.borrow_mut() = false);
            BDD_SKIP_IN_IT.with(|cell| *cell.borrow_mut() = false);
            BDD_PENDING_BLOCKED.with(|cell| *cell.borrow_mut() = false);
            BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
            let saved_it_group_depth =
                BDD_IT_GROUP_DEPTH.with(|cell| cell.replace(Some(BDD_GROUP_STACK.with(|s| s.borrow().len()))));

            BDD_LAZY_VALUES.with(|cell| {
                for (_, (_, cached)) in cell.borrow_mut().iter_mut() {
                    *cached = None;
                }
            });

            // Check for list mode - skip test execution if SIMPLE_TEST_MODE=list
            let test_mode = std::env::var("SIMPLE_TEST_MODE").unwrap_or_default();
            let list_mode = test_mode == "list";

            if list_mode {
                // List mode - just print test name and skip execution
                let indent = BDD_INDENT.with(|cell| *cell.borrow());
                let indent_str = "  ".repeat(indent);
                println!("{}{}", indent_str, name_str);
                BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = false);
                BDD_IT_GROUP_DEPTH.with(|cell| *cell.borrow_mut() = saved_it_group_depth);
                return Ok(Some(Value::Nil));
            }

            // Create a fresh environment for this test to prevent memory accumulation.
            // Each test gets its own copy of the environment that is discarded after the test.
            // This prevents values created during one test from persisting into subsequent tests.
            crate::interpreter::interpreter_call::publish_before_block_clone(env);
            let mut test_env = env.clone();

            // Use cached hooks to avoid O(n²) performance with deeply nested contexts
            let before_hooks = get_before_each_hooks_cached();
            for hook in before_hooks {
                exec_bdd_block_into(hook, &mut test_env, functions, classes, enums, impl_methods)?;
            }

            let result = exec_bdd_block_into(block, &mut test_env, functions, classes, enums, impl_methods);

            // Use cached hooks to avoid O(n²) performance with deeply nested contexts
            // and persist only writes made by after_each. The example body and
            // before_each setup remain isolated in test_env.
            test_env.clear_dirty();
            let after_hooks = get_after_each_hooks_cached();
            for hook in after_hooks {
                let _ = exec_bdd_block_into(hook, &mut test_env, functions, classes, enums, impl_methods);
            }
            crate::interpreter::block_exec::copy_back_block_writes(&test_env, env);
            // test_env is dropped here, freeing memory used by this test

            BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = false);
            BDD_IT_GROUP_DEPTH.with(|cell| *cell.borrow_mut() = saved_it_group_depth);

            let indent = BDD_INDENT.with(|cell| *cell.borrow());
            let indent_str = "  ".repeat(indent);

            // skip() called in the body wins over every other outcome: the
            // example is skipped, never a pass, and a failure after the skip
            // does not turn it into one.
            if BDD_SKIP_IN_IT.with(|cell| *cell.borrow()) {
                // The Simple skip() body already printed its "... skipped (<reason>)"
                // line, which the runner's `Results:` line counts; this marker is
                // worded so that it is not counted a second time.
                println!("{}\x1b[33m○ {} (skip in body)\x1b[0m", indent_str, name_str);
                BDD_IGNORED_TESTS.with(|cell| cell.borrow_mut().push(name_str.clone()));
                record_test_result(get_current_describe_path(), name_str.clone(), true, true);
                BDD_LAZY_VALUES.with(|cell| {
                    for (_, (_, cached)) in cell.borrow_mut().iter_mut() {
                        *cached = None;
                    }
                });
                return Ok(Some(Value::Nil));
            }

            // Check if block execution had an error first
            match result {
                Err(ref e) => {
                    // Test failed due to execution error
                    println!("{}\x1b[31m✗ {}\x1b[0m", indent_str, name_str);
                    let recorded = if BDD_EXPECT_FAILED.with(|cell| *cell.borrow()) {
                        BDD_FAILURE_MSG.with(|cell| cell.borrow().summary())
                    } else {
                        None
                    };
                    let shown = err_report_message(e.to_string(), recorded);
                    println!("{}  \x1b[31m{}\x1b[0m", indent_str, shown);
                    BDD_COUNTS.with(|cell| cell.borrow_mut().1 += 1);
                    if !BDD_FAILED_RECORDED_IN_IT.with(|cell| *cell.borrow()) {
                        BDD_TOTALS.with(|cell| cell.borrow_mut().1 += 1);
                    }
                    let desc_path = get_current_describe_path();
                    record_test_result(desc_path, name_str.clone(), false, false);
                    // Don't propagate the error - allow other tests to run
                    Ok(Some(Value::Nil))
                }
                Ok(_) => {
                    // Check if expect failed. A still-set provisional hollow-call
                    // failure (a bare `expect(<falsy call>)` with no matcher) also
                    // counts as a failure.
                    let hard_failed = BDD_EXPECT_FAILED.with(|cell| *cell.borrow());
                    let provisional = BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow());
                    // A provisional hollow-call failure only stands if NO matcher
                    // ran on the expect — a matcher means the call result was
                    // actually checked (and may legitimately be falsy, e.g.
                    // `expect(returns_zero()).to_equal(0)`).
                    let matcher_ran = BDD_MATCHER_RAN.with(|cell| *cell.borrow());
                    // Vacuity: more non-bool `expect(...)` subjects were raised
                    // than matchers ran, so at least one expect asserted nothing.
                    let needs = BDD_EXPECT_NEEDS_MATCHER.with(|cell| *cell.borrow());
                    let matchers = BDD_MATCHER_COUNT.with(|cell| *cell.borrow());
                    let vacuous = needs > matchers;
                    let failed = hard_failed || (provisional && !matcher_ran) || vacuous;
                    let mut failure_msg = BDD_FAILURE_MSG.with(|cell| cell.borrow().summary());
                    // A provisional message is a FALLBACK, never a replacement: it
                    // is reported only when no real matcher failure was recorded.
                    if failure_msg.is_none() {
                        failure_msg = BDD_PROVISIONAL_MSG.with(|cell| cell.borrow().clone());
                    }
                    if vacuous && !hard_failed {
                        let subject = BDD_VACUOUS_SUBJECT
                            .with(|cell| cell.borrow().clone())
                            .unwrap_or_else(|| "<subject>".to_string());
                        failure_msg = Some(format!(
                            "vacuous expect: expect({subject}) was never consumed by a matcher \
                             ({needs} non-bool expect(s), {matchers} matcher(s) ran). A tail method \
                             that is not a `to_*` matcher asserts nothing — chain a matcher such as \
                             .to_equal(...) / .to_contain(...), or use assert_true(...)."
                        ));
                    }

                    let pending = BDD_PENDING_IN_IT.with(|cell| *cell.borrow());
                    let desc_path = get_current_describe_path();
                    // BLOCKED: an environment-gated example -- a failure whose
                    // message is `precondition: ...` (an `Err("precondition: ...")`
                    // surfaced by the example) or `pending("BLOCKED: ...")`. Never
                    // a pass and never a failure: recorded as skipped and counted
                    // in BDD_BLOCKED_TOTAL so the verdict line carries `blocked=`.
                    // The ✗ + message lines are kept so the pure-Simple runner's
                    // `parse_blocked_examples` reads the same shape from either
                    // binary. Bug: llm_caret_env_gated_specs_no_blocked_outcome_2026-11-12.
                    let precondition_blocked = failed
                        && failure_msg
                            .as_deref()
                            .map(|m| m.trim_start().starts_with("precondition:"))
                            .unwrap_or(false);
                    let pending_blocked = !failed && pending && BDD_PENDING_BLOCKED.with(|cell| *cell.borrow());
                    if precondition_blocked || pending_blocked {
                        if precondition_blocked {
                            println!("{}\x1b[31m✗ {}\x1b[0m", indent_str, name_str);
                            if let Some(msg) = &failure_msg {
                                println!("{}  \x1b[31m{}\x1b[0m", indent_str, msg);
                            }
                        } else {
                            println!("{}\x1b[33m○ {} (pending)\x1b[0m", indent_str, name_str);
                        }
                        BDD_BLOCKED_TOTAL.with(|cell| *cell.borrow_mut() += 1);
                        BDD_IGNORED_TESTS.with(|cell| cell.borrow_mut().push(name_str.clone()));
                        record_test_result(desc_path, name_str.clone(), true, true);
                    } else if failed {
                        println!("{}\x1b[31m✗ {}\x1b[0m", indent_str, name_str);
                        if let Some(msg) = failure_msg {
                            println!("{}  \x1b[31m{}\x1b[0m", indent_str, msg);
                        }
                        BDD_COUNTS.with(|cell| cell.borrow_mut().1 += 1);
                        if !BDD_FAILED_RECORDED_IN_IT.with(|cell| *cell.borrow()) {
                            BDD_TOTALS.with(|cell| cell.borrow_mut().1 += 1);
                        }
                        record_test_result(desc_path, name_str.clone(), false, false);
                    } else if pending {
                        // Same rule as spec.spl `_execute_it`: the pending counter
                        // moved and nothing failed, so this example is pending --
                        // neither a pass nor a failure. It is recorded as skipped so
                        // the SPEC FILE VERDICT carries it, and it never reaches the
                        // passed tally or the green check.
                        println!("{}\x1b[33m○ {} (pending)\x1b[0m", indent_str, name_str);
                        BDD_IGNORED_TESTS.with(|cell| cell.borrow_mut().push(name_str.clone()));
                        record_test_result(desc_path, name_str.clone(), true, true);
                    } else {
                        println!("{}\x1b[32m✓ {}\x1b[0m", indent_str, name_str);
                        BDD_COUNTS.with(|cell| cell.borrow_mut().0 += 1);
                        BDD_TOTALS.with(|cell| cell.borrow_mut().0 += 1);
                        record_test_result(desc_path, name_str.clone(), true, false);
                    }

                    // Reset lazy value caches after each test so they are
                    // re-evaluated for the next test (fresh values per test).
                    // We reset to None (not clear) to preserve the definitions.
                    BDD_LAZY_VALUES.with(|cell| {
                        for (_, (_, cached)) in cell.borrow_mut().iter_mut() {
                            *cached = None;
                        }
                    });

                    Ok(Some(result?))
                }
            }
        }
        "step" => {
            // Manual-only scenario marker consumed by spipe-docgen.  The runtime
            // body is `pub fn step(description: text)` in
            // src/lib/nogc_sync_mut/spec.spl, which is a documented no-op, and the
            // native path supplies the same no-op via
            // `spipe_inline_helpers()` in
            // src/app/test_runner/nogc_sync_mut/test_runner_execute.spl.
            //
            // This table had no arm for it, so on the interpret path every
            // example calling the documented `step(...)` DSL marker died with
            // "semantic: function `step` not found" — the whole example was
            // reported failed even though nothing it asserted was wrong.
            //
            // The description is deliberately NOT evaluated: `step` ignores it
            // (spec.spl only early-returns on ""), and descriptions are free
            // text that would otherwise hit FString interpolation errors, the
            // same reason `describe` above uses `extract_desc_str`.
            //
            // BDD builtins are consulted at Priority 3 in
            // interpreter_call/mod.rs, ahead of the user function registry at
            // Priority 4, so a spec that defines its own `step` (for example
            // test/05_perf/stress/multicore_green_fanout_spec.spl's
            // `fn step(name: text) -> i64`) must keep winning.  Returning None
            // falls through to that lookup instead of shadowing it with a no-op.
            if functions.contains_key("step") {
                return Ok(None);
            }
            Ok(Some(Value::Nil))
        }
        "planned" => {
            // Future-implementation marker: a spec declared before its feature
            // exists. Bookkeeping mirrors `pending` (never pass, never fail,
            // counted into the total) so dashboards can report planned work
            // separately from failures. Runtime body: src/lib/nogc_sync_mut/
            // spec.spl `planned` (live on the self-hosted binary).
            let name_str = extract_desc_str(args, "unnamed");

            let indent = BDD_INDENT.with(|cell| *cell.borrow());
            let indent_str = "  ".repeat(indent);

            println!("{}\x1b[33m○ {} (planned)\x1b[0m", indent_str, name_str);

            // Planned work is neither a pass nor a failure; see `pending`.
            record_describe_level_skip(name_str);

            Ok(Some(Value::Nil))
        }
        "pending" | "pending_it" => {
            // A spec unit-testing the legacy vendored `std.spec.dsl` binds
            // `pending "desc":` to its `.spl` body, which reads that module's
            // `current_group` -- state the builtin `describe` arm never sets.
            // Register the skipped example in the builtin harness directly
            // (see `caller_binds_legacy_vendored_dsl`).
            if caller_binds_legacy_vendored_dsl(name) {
                if let Some(done) = register_legacy_dsl_example(
                    args,
                    |fields| {
                        fields.insert("is_skipped".to_string(), Value::Bool(true));
                    },
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(Some(done));
                }
            }
            // The BDD table is consulted before regular function dispatch. Keep
            // the historical standalone marker only when no Simple definition
            // owns this name; otherwise let the Simple DSL body run and reconcile
            // its outcome in `begin_spec_dsl_call` / `finish_spec_dsl_call` so
            // governance rejections (e.g. SIMPLE_SAFETY_PROFILE=critical) fail
            // instead of silently passing/skipping.
            if env.get(name).is_some() || functions.contains_key(name) {
                return Ok(None);
            }

            let name_str = extract_desc_str(args, "unnamed");

            if BDD_INSIDE_IT.with(|cell| *cell.borrow()) {
                BDD_PENDING_IN_IT.with(|cell| *cell.borrow_mut() = true);
                if name_str.trim_start().starts_with("BLOCKED:") {
                    BDD_PENDING_BLOCKED.with(|cell| *cell.borrow_mut() = true);
                }
                return Ok(Some(Value::Nil));
            }

            let indent = BDD_INDENT.with(|cell| *cell.borrow());
            let indent_str = "  ".repeat(indent);

            println!("{}\x1b[33m○ {} (skipped)\x1b[0m", indent_str, name_str);

            // A pending example is neither a pass nor a failure: it is recorded
            // as skipped (carried by the verdict) and never enters the passed
            // tally behind the per-describe "N examples, M failures" line.
            record_describe_level_skip(name_str);

            Ok(Some(Value::Nil))
        }
        "ignore_it" => {
            // Legacy vendored `std.spec.dsl` form (see `pending` above): the
            // `.spl` body tags the example "ignored" and, unless
            // RUN_SLOW_TESTS opts in, also skips it.
            if caller_binds_legacy_vendored_dsl(name) {
                if let Some(done) = register_legacy_dsl_example(
                    args,
                    |fields| {
                        fields.insert(
                            "tags".to_string(),
                            Value::array(vec![Value::text("ignored".to_string())]),
                        );
                        let run_slow = std::env::var("RUN_SLOW_TESTS").unwrap_or_default();
                        if run_slow != "1" && run_slow != "true" {
                            fields.insert("is_skipped".to_string(), Value::Bool(true));
                        }
                    },
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )? {
                    return Ok(Some(done));
                }
            }
            Ok(None)
        }
        "skip" | "skip_it" | "skip_context" => {
            // Let the Simple spec library body run first via `begin_spec_dsl_call` /
            // `finish_spec_dsl_call`; only valid non-rejected skips mark the example
            // or describe skipped.
            Ok(None)
        }
        "expect" => {
            BDD_EXPECT_SEQ.with(|cell| *cell.borrow_mut() += 1);
            // Two call forms reach this handler:
            //   (1) `expect(value).to_equal(other)` — caller chains `.to_equal(...)`
            //       through interpreter_method/mod.rs, which sets BDD_EXPECT_FAILED
            //       on mismatch.  Here we just need to return `value` so the chain
            //       sees it as the receiver.
            //   (2) `expect <expr>` / `expect a == b` — the test_runner matcher
            //       preprocessor (`rewrite_method_expect_line`) folds method-form
            //       calls into this infix shape.  No `.to_*()` chain follows, so
            //       this handler is the ONLY place that can record assertion
            //       failure.  Previously the value was returned unchecked, which
            //       silently false-greened every infix-form assertion in
            //       interpreter mode (`bin/simple test`).  See
            //       feedback_compile_mode_false_greens.md (2026-05-02 update)
            //       and bug_test_runner_load_only_false_green_2026-05-02.md.
            //
            // To distinguish the two, inspect args[0].value: when it is a
            // comparison `Expr::Binary` we evaluate both sides and record a
            // matcher-style failure message; for any other expression we fall
            // back to a Bool(false) check on the evaluated value.  In both
            // cases the resulting evaluated value is still returned so a
            // downstream `.to(matcher)` chain (form (1)) keeps working.
            if args.is_empty() {
                return Ok(Some(Value::Bool(false)));
            }
            let arg_expr = &args[0].value;
            // Comparison-form: `expect a == b`, `expect a != b`, `expect a > b`, …
            // Only genuine comparison operators are handled here. Arithmetic /
            // bitwise binaries like `expect(0 * 0).to_equal(0)` are ordinary
            // subject expressions whose chained `.to_*()` matcher is
            // authoritative — they must fall through to the general path rather
            // than be truthiness-checked here (a falsy result like 0 wrongly
            // failed with "expected 0 ? 0 to hold").
            let is_cmp_form = matches!(arg_expr, Expr::Binary { op, .. }
                if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq));
            if is_cmp_form {
                if let Expr::Binary { op, left, right } = arg_expr {
                    // A `.?` compared against a literal `nil` is a T? value
                    // comparison (`opt.? == nil`), the documented contract; the
                    // bool collapse would turn it into `false == nil` and
                    // diverge from `simple run`. Keep the payload there.
                    //
                    // Each operand is evaluated EXACTLY ONCE (left, then right);
                    // every arm below works on these values. Re-evaluating the
                    // subject re-ran side-effecting operands, so
                    // `expect(store.allocate_id() > id)` asserted on a second
                    // allocation (bug method_chain_poisons_receiver_type_2026-09-16).
                    let left_raw = evaluate_expr(left, env, functions, classes, enums, impl_methods)?;
                    let right_raw = evaluate_expr(right, env, functions, classes, enums, impl_methods)?;
                    let left_val = if matches!(right.as_ref(), Expr::Nil) {
                        left_raw.clone()
                    } else {
                        collapse_assertion_operand(left, &left_raw)
                    };
                    let right_val = if matches!(left.as_ref(), Expr::Nil) {
                        right_raw.clone()
                    } else {
                        collapse_assertion_operand(right, &right_raw)
                    };
                    let (matched, op_word) = match op {
                        // `==` / `!=` defer to the standard binary evaluator too,
                        // so nil/`Option::None`, `Some(payload)` vs payload,
                        // `__eq__`/`__ne__`, `u64` words, and mixed int/float
                        // promotion match `simple run` (a raw `nullable_eq` here
                        // missed `__eq__` and int/float promotion).
                        BinOp::Eq | BinOp::NotEq => {
                            // Keep the original indexed expressions as well as their already
                            // evaluated values. Synthetic locals lose their array element type.
                            let matched = if let Some(equal) = crate::interpreter::numeric_array::indexed_integer_equality(
                                (left, &left_val), (right, &right_val), env, functions, classes,
                            ) {
                                if *op == BinOp::Eq { equal } else { !equal }
                            } else if let Some(equal) =
                                crate::interpreter::uint64_literal_word_eq(left, &left_val, right, &right_val)
                            {
                                if *op == BinOp::Eq { equal } else { !equal }
                            } else {
                                eval_cmp_on_values(
                                    *op, left_val.clone(), right_val.clone(), env, functions, classes, enums, impl_methods,
                                )?.truthy()
                            };
                            (matched, if *op == BinOp::Eq { "equal" } else { "not equal" })
                        }
                        // Ordered comparisons (<, <=, >, >=): defer to the
                        // standard binary-expr evaluator and check truthiness on
                        // the resulting Bool — this avoids re-implementing
                        // ordering semantics for every Value variant.
                        //
                        // A false ordered comparison marks only a PROVISIONAL
                        // failure, never a hard one, because a chained matcher
                        // like `expect(5 < 3).to_equal(false)` is authoritative:
                        // the `.to_*()` arm clears the provisional flag and
                        // records its own result (a passing matcher does NOT
                        // clear a hard BDD_EXPECT_FAILED — see
                        // interpreter_method/mod.rs).  Hard-failing here
                        // false-reddened every `expect(a < b).to_equal(false)`
                        // even though the assertion passes.  A bare
                        // `expect a < b` with no matcher still fails: at example
                        // end a standing provisional with no matcher_ran counts
                        // as a failure (mirrors the call-expr path below).
                        _ => {
                            let op_sym = match op {
                                BinOp::Lt => "<",
                                BinOp::LtEq => "<=",
                                BinOp::Gt => ">",
                                BinOp::GtEq => ">=",
                                _ => "?",
                            };
                            let value = eval_cmp_on_values(
                                *op,
                                left_raw,
                                right_raw,
                                env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            )?;
                            if !value.truthy() {
                                BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = true);
                                BDD_PROVISIONAL_SEQ
                                    .with(|cell| *cell.borrow_mut() = BDD_EXPECT_SEQ.with(|seq| *seq.borrow()));
                                BDD_PROVISIONAL_MSG.with(|cell| {
                                    *cell.borrow_mut() = Some(format!(
                                        "expected {} {} {} to hold",
                                        left_val.to_display_string(),
                                        op_sym,
                                        right_val.to_display_string(),
                                    ));
                                });
                            }
                            return Ok(Some(value));
                        }
                    };
                    // Same rationale as the ordered-comparison arm above: a
                    // false `==`/`!=` is only a PROVISIONAL failure, never a
                    // hard one, because a chained matcher like
                    // `expect(a == b).to_be(false)` is authoritative — the
                    // `.to_*()` arm clears the provisional flag and records
                    // its own (passing) result. Hard-failing here false-
                    // reddened every `expect(a == b).to_be(false)` /
                    // `expect(a != b).to_be(true)` even though the assertion
                    // legitimately passes, because a passing matcher does NOT
                    // clear a hard BDD_EXPECT_FAILED (see
                    // interpreter_method/mod.rs). A bare `expect a == b` with
                    // no matcher still fails: at example end a standing
                    // provisional with no matcher_ran counts as a failure
                    // (mirrors the ordered-comparison and call-expr paths).
                    if !matched {
                        BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = true);
                        BDD_PROVISIONAL_SEQ.with(|cell| *cell.borrow_mut() = BDD_EXPECT_SEQ.with(|seq| *seq.borrow()));
                        BDD_PROVISIONAL_MSG.with(|cell| {
                            *cell.borrow_mut() = Some(format!(
                                "expected {} to {} {}",
                                left_val.to_display_string(),
                                op_word,
                                right_val.to_display_string(),
                            ));
                        });
                    }
                    return Ok(Some(Value::Bool(matched)));
                }
            }
            // General `expect <expr>` / method-form receiver path.
            //
            // A matcher-less `expect(<subject>)` asserts that the subject is
            // truthy. That is not a new rule invented here: it is what the
            // three sibling subject shapes handled above already mean. An
            // equality/inequality subject (`expect(a == b)`), an ordered
            // comparison (`expect(a < b)`) and a call subject
            // (`expect(f())`) each mark a falsy result PROVISIONAL and fail
            // the example when no matcher follows. A plain literal or
            // identifier subject was the only shape that asserted nothing, so
            // `expect(flag)` with `flag == false` reported PASS
            // (doc/08_tracking/bug/bare_assert_statement_vacuity_2026-08-02.md
            // OPEN 2). Marking it PROVISIONAL restores consistency across the
            // four shapes rather than adding a fourth semantics.
            //
            // PROVISIONAL, never hard: the `.to_*()` matcher arm in
            // interpreter_method/mod.rs clears BDD_EXPECT_PROVISIONAL and sets
            // BDD_MATCHER_RAN before evaluating, so a chained form stays
            // authoritative. This is why the historical objection recorded in
            // this comment's earlier revision — that eagerly marking
            // `Bool(false)` broke `expect(false).to_equal(false)` — no longer
            // applies: that objection predates BDD_EXPECT_PROVISIONAL and
            // described eagerly setting the HARD BDD_EXPECT_FAILED flag, which
            // a passing matcher does NOT clear. Nothing here sets the hard
            // flag.
            let value = eval_arg(
                args,
                0,
                Value::Bool(false),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            // `.?` in an assertion SUBJECT position is a presence question, not
            // a payload pass-through — see `eval_assertion_operand`.
            let value = if matches!(arg_expr, Expr::ExistsCheck(_)) {
                Value::Bool(!matches!(value, Value::Nil))
            } else {
                value
            };
            // Vacuity gate: a non-bool subject MUST be consumed by a matcher.
            // Truthiness on a text/number/list/object subject asserts nothing.
            if !matches!(value, Value::Bool(_)) {
                BDD_EXPECT_NEEDS_MATCHER.with(|cell| *cell.borrow_mut() += 1);
                BDD_VACUOUS_SUBJECT.with(|cell| {
                    let mut slot = cell.borrow_mut();
                    if slot.is_none() {
                        *slot = Some(value.to_display_string());
                    }
                });
            }
            if !value.truthy() {
                // Provisional only: if a `.to_*()` matcher follows, it clears this
                // (the subject IS being checked, and a falsy value like 0/false/""
                // may be exactly what the matcher expects). If no matcher follows,
                // it stands as a hollow-expect failure at example end.
                BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = true);
                BDD_PROVISIONAL_SEQ.with(|cell| *cell.borrow_mut() = BDD_EXPECT_SEQ.with(|seq| *seq.borrow()));
                BDD_PROVISIONAL_MSG.with(|cell| {
                    *cell.borrow_mut() = Some(format!(
                        "expected subject to be truthy, got {}",
                        value.to_display_string(),
                    ));
                });
            }
            Ok(Some(value))
        }
        "shared_examples" => {
            let name = eval_arg(
                args,
                0,
                Value::text("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s.clone(),
                _ => "unnamed".to_string(),
            };
            let block = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;

            BDD_SHARED_EXAMPLES.with(|cell| {
                cell.borrow_mut().insert(name_str.clone(), block);
            });

            Ok(Some(Value::Nil))
        }
        "it_behaves_like" | "include_examples" => {
            let name = eval_arg(
                args,
                0,
                Value::text("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s.clone(),
                _ => "unnamed".to_string(),
            };

            let block = BDD_SHARED_EXAMPLES.with(|cell| cell.borrow().get(&name_str).cloned());

            match block {
                Some(block) => {
                    let indent = BDD_INDENT.with(|cell| *cell.borrow());
                    let indent_str = "  ".repeat(indent);
                    println!("{}behaves like {}", indent_str, name_str);

                    BDD_INDENT.with(|cell| *cell.borrow_mut() += 1);
                    let result = exec_block_value(block, env, functions, classes, enums, impl_methods);
                    BDD_INDENT.with(|cell| *cell.borrow_mut() -= 1);

                    Ok(Some(result?))
                }
                None => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("define the shared example with shared_examples() before using it_behaves_like()");
                    Err(CompileError::semantic_with_context(
                        format!("shared example '{}' not found", name_str),
                        ctx,
                    ))
                }
            }
        }
        // Suite-scoped `after_all`. `before_all` is deliberately NOT intercepted
        // here: `std.spec`'s own `before_all` already runs its block at the
        // declaration point and that half worked, whereas intercepting it here
        // ran the block against a different env and cost the LATER `after_all`
        // hook its write-back to the module global.
        //
        // This runner has no separate collect-then-execute phase (a `describe`
        // body EXECUTES as it is read), so `after_all` is deferred onto a
        // per-group stack and drained when the enclosing group's body ends.
        // Same contract as `std.spec` (src/lib/nogc_sync_mut/spec.spl).
        "after_all" => {
            let block = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            BDD_AFTER_ALL.with(|cell| {
                let mut hooks = cell.borrow_mut();
                if let Some(current) = hooks.last_mut() {
                    current.push(block.clone());
                }
            });
            if caller_binds_legacy_vendored_dsl(name) {
                mirror_hook_into_current_group("AfterAll", &block);
            }
            Ok(Some(Value::Nil))
        }
        "before_each" => {
            let block = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;

            BDD_BEFORE_EACH.with(|cell| {
                let mut hooks = cell.borrow_mut();
                if let Some(current) = hooks.last_mut() {
                    current.push(block.clone());
                }
            });
            if caller_binds_legacy_vendored_dsl(name) {
                mirror_hook_into_current_group("BeforeEach", &block);
            }
            // Invalidate hook cache when new hook is added
            invalidate_hook_caches();

            Ok(Some(Value::Nil))
        }
        "after_each" => {
            let block = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;

            BDD_AFTER_EACH.with(|cell| {
                let mut hooks = cell.borrow_mut();
                if let Some(current) = hooks.last_mut() {
                    current.push(block.clone());
                }
            });
            if caller_binds_legacy_vendored_dsl(name) {
                mirror_hook_into_current_group("AfterEach", &block);
            }
            // Invalidate hook cache when new hook is added
            invalidate_hook_caches();

            Ok(Some(Value::Nil))
        }
        "before_all" => {
            // Not intercepted for the modern `std.spec` family (see the
            // `after_all` note above): only a call bound to the legacy
            // vendored `std.spec.dsl` is answered here. Its `.spl` body
            // would add a `Hook.BeforeAll` to the current group's `hooks`,
            // which the Rust harness keeps, so mirror it there.
            if !caller_binds_legacy_vendored_dsl(name) {
                return Ok(None);
            }
            let block = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            mirror_hook_into_current_group("BeforeAll", &block);
            Ok(Some(Value::Nil))
        }
        "context_def" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };
            let block = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;

            BDD_CONTEXT_DEFS.with(|cell| {
                cell.borrow_mut().insert(name_str, vec![block]);
            });

            Ok(Some(Value::Nil))
        }
        "given_lazy" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };
            let block = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;

            BDD_LAZY_VALUES.with(|cell| {
                cell.borrow_mut().insert(name_str, (block, None));
            });

            Ok(Some(Value::Nil))
        }
        "given" => {
            let first_arg = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;

            match &first_arg {
                Value::Symbol(ctx_name) => {
                    let ctx_block = BDD_CONTEXT_DEFS.with(|cell| cell.borrow().get(ctx_name).cloned());
                    if let Some(blocks) = ctx_block {
                        for block in blocks {
                            exec_block_value(block, env, functions, classes, enums, impl_methods)?;
                        }
                    }
                }
                _ => {
                    if args.len() >= 2 {
                        let block = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
                        exec_block_value(block, env, functions, classes, enums, impl_methods)?;
                    } else {
                        exec_block_value(first_arg, env, functions, classes, enums, impl_methods)?;
                    }
                }
            }

            Ok(Some(Value::Nil))
        }
        "let_lazy" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };
            let block = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;

            BDD_LAZY_VALUES.with(|cell| {
                cell.borrow_mut().insert(name_str, (block, None));
            });

            Ok(Some(Value::Nil))
        }
        "get_let" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };

            let cached = BDD_LAZY_VALUES.with(|cell| cell.borrow().get(&name_str).cloned());

            match cached {
                Some((_block, Some(value))) => Ok(Some(value)),
                Some((block, None)) => {
                    let value = exec_block_value(block.clone(), env, functions, classes, enums, impl_methods)?;
                    BDD_LAZY_VALUES.with(|cell| {
                        if let Some(entry) = cell.borrow_mut().get_mut(&name_str) {
                            entry.1 = Some(value.clone());
                        }
                    });
                    Ok(Some(value))
                }
                None => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("define the lazy value with let_lazy() or given_lazy() before using get_let()");
                    Err(CompileError::semantic_with_context(
                        format!("no lazy value found for '{}'", name_str),
                        ctx,
                    ))
                }
            }
        }
        "has_let" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };

            let exists = BDD_LAZY_VALUES.with(|cell| cell.borrow().contains_key(&name_str));

            Ok(Some(Value::Bool(exists)))
        }
        // Resource fixtures with automatic cleanup
        "resource" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };
            let factory = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;

            // Register the factory block (resource not created yet)
            BDD_RESOURCE_VALUES.with(|cell| {
                cell.borrow_mut().insert(name_str, (factory, None));
            });

            Ok(Some(Value::Nil))
        }
        "get_resource" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };

            let cached = BDD_RESOURCE_VALUES.with(|cell| cell.borrow().get(&name_str).cloned());

            match cached {
                Some((_factory, Some(value))) => Ok(Some(value)),
                Some((factory, None)) => {
                    // Create the resource by calling the factory
                    let value = exec_block_value(factory.clone(), env, functions, classes, enums, impl_methods)?;
                    BDD_RESOURCE_VALUES.with(|cell| {
                        if let Some(entry) = cell.borrow_mut().get_mut(&name_str) {
                            entry.1 = Some(value.clone());
                        }
                    });
                    Ok(Some(value))
                }
                None => {
                    let ctx = ErrorContext::new()
                        .with_code(codes::UNDEFINED_VARIABLE)
                        .with_help("define the resource with resource() before using get_resource()");
                    Err(CompileError::semantic_with_context(
                        format!("no resource found for '{}'", name_str),
                        ctx,
                    ))
                }
            }
        }
        "has_resource" => {
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };

            let exists = BDD_RESOURCE_VALUES.with(|cell| {
                cell.borrow()
                    .get(&name_str)
                    .map(|(_, cached)| cached.is_some())
                    .unwrap_or(false)
            });

            Ok(Some(Value::Bool(exists)))
        }
        "cleanup_resource" => {
            // Cleanup a specific resource by name (calls close() if available)
            let name = eval_arg(
                args,
                0,
                Value::Symbol("unnamed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match &name {
                Value::Symbol(s) => s.clone(),
                Value::Str(s) => s.as_ref().clone(),
                _ => "unnamed".to_string(),
            };

            // Get and remove the resource
            let resource = BDD_RESOURCE_VALUES.with(|cell| {
                let mut resources = cell.borrow_mut();
                if let Some((factory, cached)) = resources.get_mut(&name_str) {
                    cached.take()
                } else {
                    None
                }
            });

            // Try to call close() on the resource if it was created
            if let Some(resource_value) = resource {
                // Try to call close() method using the interpreter's method dispatch
                // This is a best-effort cleanup - if close() doesn't exist, we just drop the value
                if let Value::Object { class, fields } = &resource_value {
                    if let Some(class_def) = classes.get(class).cloned() {
                        if let Some(method) = class_def.methods.iter().find(|m| m.name == "close") {
                            // Call close() method
                            let mut local_env = env.clone();
                            local_env.insert("self".to_string(), resource_value.clone());
                            for (k, v) in fields.iter() {
                                local_env.insert(k.clone(), v.clone());
                            }
                            let _ = crate::interpreter::exec_block(
                                &method.body,
                                &mut local_env,
                                functions,
                                classes,
                                enums,
                                impl_methods,
                            );
                        }
                    }
                }
            }

            Ok(Some(Value::Nil))
        }
        "cleanup_all_resources" => {
            // Cleanup all resources (called at end of test)
            let resources: Vec<(String, Option<Value>)> = BDD_RESOURCE_VALUES
                .with(|cell| cell.borrow().iter().map(|(k, (_, v))| (k.clone(), v.clone())).collect());

            // Clean up in reverse order (LIFO)
            for (name, cached) in resources.into_iter().rev() {
                if let Some(resource_value) = cached {
                    if let Value::Object { class, fields } = &resource_value {
                        if let Some(class_def) = classes.get(class).cloned() {
                            if let Some(method) = class_def.methods.iter().find(|m| m.name == "close") {
                                let mut local_env = env.clone();
                                local_env.insert("self".to_string(), resource_value.clone());
                                for (k, v) in fields.iter() {
                                    local_env.insert(k.clone(), v.clone());
                                }
                                let _ = crate::interpreter::exec_block(
                                    &method.body,
                                    &mut local_env,
                                    functions,
                                    classes,
                                    enums,
                                    impl_methods,
                                );
                            }
                        }
                    }
                }
            }

            // Clear all resource entries
            BDD_RESOURCE_VALUES.with(|cell| cell.borrow_mut().clear());

            Ok(Some(Value::Nil))
        }
        // BDD Matchers
        "be_true" => Ok(Some(Value::Matcher(MatcherValue::BeTrue))),
        "be_false" => Ok(Some(Value::Matcher(MatcherValue::BeFalse))),
        "contain" | "include" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let needle_str = needle.to_display_string();
            Ok(Some(Value::Matcher(MatcherValue::Contains(needle_str))))
        }
        "eq" => {
            let expected = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::Matcher(MatcherValue::Exact(Box::new(expected)))))
        }
        "GreaterThan" | "to_be_greater_than" => {
            let threshold = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            let n = match threshold {
                Value::Int(i) => i,
                Value::Float(f) => f as i64,
                _ => 0,
            };
            Ok(Some(Value::Matcher(MatcherValue::GreaterThan(n))))
        }
        "LessThan" | "to_be_less_than" => {
            let threshold = eval_arg(args, 0, Value::Int(0), env, functions, classes, enums, impl_methods)?;
            let n = match threshold {
                Value::Int(i) => i,
                Value::Float(f) => f as i64,
                _ => 0,
            };
            Ok(Some(Value::Matcher(MatcherValue::LessThan(n))))
        }
        "to_equal" | "to_be" => {
            // Alias for eq
            let expected = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            Ok(Some(Value::Matcher(MatcherValue::Exact(Box::new(expected)))))
        }
        "to_contain" | "to_include" => {
            let needle = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let needle_str = match &needle {
                Value::Str(s) => s.as_ref().clone(),
                other => other.to_display_string(),
            };
            Ok(Some(Value::Matcher(MatcherValue::Contains(needle_str))))
        }
        "be_close_to" => {
            let target = eval_arg(args, 0, Value::Float(0.0), env, functions, classes, enums, impl_methods)?;
            let epsilon = if args.len() > 1 {
                eval_arg(
                    args,
                    1,
                    Value::Float(0.001),
                    env,
                    functions,
                    classes,
                    enums,
                    impl_methods,
                )?
            } else {
                Value::Float(0.001)
            };
            let target_f = match target {
                Value::Float(f) => f,
                Value::Int(i) => i as f64,
                _ => 0.0,
            };
            let epsilon_f = match epsilon {
                Value::Float(f) => f,
                Value::Int(i) => i as f64,
                _ => 0.001,
            };
            Ok(Some(Value::Matcher(MatcherValue::BeCloseTo {
                target: target_f,
                epsilon: epsilon_f,
            })))
        }
        // Standalone assertion functions
        "assert_true" => {
            let val = eval_arg(
                args,
                0,
                Value::Bool(false),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            if !is_condition_present(args.first().map(|a| &a.value), &val) {
                record_assertion_failure(format!("assert_true failed: got {}", val.to_display_string()))?;
            }
            Ok(Some(Value::Nil))
        }
        "assert_false" => {
            let val = eval_arg(args, 0, Value::Bool(true), env, functions, classes, enums, impl_methods)?;
            if is_condition_present(args.first().map(|a| &a.value), &val) {
                record_assertion_failure(format!("assert_false failed: got {}", val.to_display_string()))?;
            }
            Ok(Some(Value::Nil))
        }
        "assert_nil" => {
            let val = eval_arg(args, 0, Value::Bool(true), env, functions, classes, enums, impl_methods)?;
            // `nil` has two runtime representations: the bare `Value::Nil` literal and
            // `Option::None` (what a `T?`-returning function yields for `return nil`).
            // Both mean "absent", and `== nil` / `expect(x).to_be_nil()` already accept
            // both via `Value::is_nil_like()`. `assert_nil` must agree, or a correct
            // `Option::None` result fails the matcher. Still strict: `Some(_)`,
            // `Result::Err`, `false`, `0`, and `""` are all NOT nil.
            if !val.is_nil_like() {
                record_assertion_failure(format!("assert_nil failed: got {}", val.to_display_string()))?;
            }
            Ok(Some(Value::Nil))
        }
        "assert_not_nil" => {
            let val = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            // Mirror of `assert_nil`: `Option::None` is nil, so it must FAIL here.
            // The old `val == Value::Nil` test let a typed `None` pass as "not nil".
            if val.is_nil_like() {
                record_assertion_failure(format!("assert_not_nil failed: got {}", val.to_display_string()))?;
            }
            Ok(Some(Value::Nil))
        }
        "assert_equal" | "assert_eq" => {
            let actual = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let expected = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let equal = eval_cmp_on_values(
                BinOp::Eq,
                actual.clone(),
                expected.clone(),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
            .truthy();
            if !equal {
                record_assertion_failure(format!(
                    "assert_equal failed: expected {}, got {}",
                    expected.to_display_string(),
                    actual.to_display_string(),
                ))?;
            }
            Ok(Some(Value::Nil))
        }
        "assert_not_equal" | "assert_ne" => {
            let actual = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let expected = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let not_equal = eval_cmp_on_values(
                BinOp::NotEq,
                actual.clone(),
                expected.clone(),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?
            .truthy();
            if !not_equal {
                record_assertion_failure(format!(
                    "assert_not_equal failed: both sides equal {}",
                    expected.to_display_string(),
                ))?;
            }
            Ok(Some(Value::Nil))
        }
        "assert_contains" => {
            let haystack = eval_arg(
                args,
                0,
                Value::text(String::new()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let needle = eval_arg(
                args,
                1,
                Value::text(String::new()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let haystack_s = haystack.to_display_string();
            let needle_s = needle.to_display_string();
            if !haystack_s.contains(&needle_s) {
                record_assertion_failure(format!(
                    "assert_contains failed: '{}' does not contain '{}'",
                    haystack_s, needle_s,
                ))?;
            }
            Ok(Some(Value::Nil))
        }
        // `fail` and `fail_test` are spec-author-facing aliases (use
        // std.spec.*); all three report through the same failing-assertion
        // path. `fail_test` (src/lib/nogc_sync_mut/spec.spl) is a plain
        // wrapper calling `fail_assertion` — it was missing from this
        // interpreter-builtin whitelist even though it's `pub fn` and
        // explicitly imported, so normal function resolution was reached
        // and failed with "function `fail_test` not found" instead of
        // ever running the wrapper body.
        "fail" | "fail_assertion" | "fail_test" => {
            let msg = eval_arg(
                args,
                0,
                Value::text("assertion failed".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            record_assertion_failure(msg.to_display_string())?;
            Ok(Some(Value::Nil))
        }
        // BDD Registry SFFI functions - shared across all modules
        "__bdd_register_group" => {
            let group = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            BDD_REGISTRY_GROUPS.with(|cell: &BddGroupsCell| {
                cell.borrow_mut().push(group);
            });
            Ok(Some(Value::Nil))
        }
        "__bdd_get_all_groups" => {
            let groups = BDD_REGISTRY_GROUPS.with(|cell: &BddGroupsCell| cell.borrow().clone());
            Ok(Some(Value::array(groups)))
        }
        "__bdd_clear_groups" => {
            BDD_REGISTRY_GROUPS.with(|cell: &BddGroupsCell| {
                cell.borrow_mut().clear();
            });
            Ok(Some(Value::Nil))
        }
        "__bdd_register_context" => {
            let name = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s,
                _ => "".to_string(),
            };
            let ctx_def = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            BDD_REGISTRY_CONTEXTS.with(|cell: &BddContextsCell| {
                cell.borrow_mut().insert(name_str, ctx_def);
            });
            Ok(Some(Value::Nil))
        }
        "__bdd_get_context" => {
            let name = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s,
                _ => "".to_string(),
            };
            let result = BDD_REGISTRY_CONTEXTS.with(|cell: &BddContextsCell| cell.borrow().get(&name_str).cloned());
            match result {
                Some(ctx) => Ok(Some(Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: "Some".to_string(),
                    payload: Some(Box::new(ctx)),
                })),
                None => Ok(Some(Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: "None".to_string(),
                    payload: None,
                })),
            }
        }
        "__bdd_clear_contexts" => {
            BDD_REGISTRY_CONTEXTS.with(|cell: &BddContextsCell| {
                cell.borrow_mut().clear();
            });
            Ok(Some(Value::Nil))
        }
        "__bdd_register_shared_examples" => {
            let name = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s,
                _ => "".to_string(),
            };
            let shared_def = eval_arg(args, 1, Value::Nil, env, functions, classes, enums, impl_methods)?;
            BDD_REGISTRY_SHARED.with(|cell: &BddSharedCell| {
                cell.borrow_mut().insert(name_str, shared_def);
            });
            Ok(Some(Value::Nil))
        }
        "__bdd_get_shared_examples" => {
            let name = eval_arg(
                args,
                0,
                Value::text("".to_string()),
                env,
                functions,
                classes,
                enums,
                impl_methods,
            )?;
            let name_str = match name {
                Value::Str(s) => s.as_ref().clone(),
                Value::Symbol(s) => s,
                _ => "".to_string(),
            };
            let result = BDD_REGISTRY_SHARED.with(|cell: &BddSharedCell| cell.borrow().get(&name_str).cloned());
            match result {
                Some(shared) => Ok(Some(Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: "Some".to_string(),
                    payload: Some(Box::new(shared)),
                })),
                None => Ok(Some(Value::Enum {
                    enum_name: "Option".to_string(),
                    variant: "None".to_string(),
                    payload: None,
                })),
            }
        }
        "__bdd_clear_shared_examples" => {
            BDD_REGISTRY_SHARED.with(|cell: &BddSharedCell| {
                cell.borrow_mut().clear();
            });
            Ok(Some(Value::Nil))
        }
        "__bdd_reset_registry" => {
            BDD_REGISTRY_GROUPS.with(|cell: &BddGroupsCell| {
                cell.borrow_mut().clear();
            });
            BDD_REGISTRY_CONTEXTS.with(|cell: &BddContextsCell| {
                cell.borrow_mut().clear();
            });
            BDD_REGISTRY_SHARED.with(|cell: &BddSharedCell| {
                cell.borrow_mut().clear();
            });
            Ok(Some(Value::Nil))
        }
        // Panic capture boundary behind `std.spec.expect_panic`. The block is
        // called exactly like `block()` in the Simple fallback body; only a
        // panic is caught (its message, without the `panic: ` prefix, is the
        // result), so a typo or a failing builtin inside the block still fails
        // the example. No panic evaluates to `None`.
        "spec_catch_panic" => {
            let block = eval_arg(args, 0, Value::Nil, env, functions, classes, enums, impl_methods)?;
            let result = call_spec_panic_block(block, env, functions, classes, enums, impl_methods);
            match spec_panic_outcome(result)? {
                Some(msg) => Ok(Some(Value::some(Value::text(msg)))),
                None => Ok(Some(Value::none())),
            }
        }
        _ => Ok(None),
    }
}

/// Call `block` with no arguments through the ordinary call path, so the
/// boundary sees the same semantics as the fallback body's `block()`.
fn call_spec_panic_block(
    block: Value,
    env: &mut Env,
    functions: &mut HashMap<String, Arc<FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &Enums,
    impl_methods: &ImplMethods,
) -> Result<Value, CompileError> {
    let temp = "\u{0}spec_catch_panic_block".to_string();
    let saved = env.get(&temp).cloned();
    env.insert(temp.clone(), block);
    let call = Expr::Call {
        callee: Box::new(Expr::Identifier(temp.clone())),
        args: Vec::new(),
    };
    let result = evaluate_expr(&call, env, functions, classes, enums, impl_methods);
    match saved {
        Some(prev) => {
            env.insert(temp, prev);
        }
        None => {
            env.remove(&temp);
        }
    }
    result
}

/// Message of a `panic(...)` / `panic!(...)` error, or None for any other error.
/// Both seed panic paths build `CompileError::panic_raised`, so this matches on
/// the `codes::PANIC` code and reads the preserved original message; a wrapper
/// that prefixed the text (`name_callee` on an argument-binding panic) cannot
/// hide it.
fn spec_panic_message(err: &CompileError) -> Option<String> {
    err.panic_payload().map(|m| m.to_string())
}

/// Ok(Some(msg)) when the block panicked, Ok(None) when it completed, and the
/// original error for every non-panic failure (it must not be swallowed).
fn spec_panic_outcome(result: Result<Value, CompileError>) -> Result<Option<String>, CompileError> {
    match localize_bdd_return(result) {
        Ok(_) => Ok(None),
        Err(e) => match spec_panic_message(&e) {
            Some(msg) => Ok(Some(msg)),
            None => Err(e),
        },
    }
}

/// Clear all BDD testing state.
///
/// This function clears all thread-local BDD state to prevent memory leaks
/// and state pollution between test files. It clears:
/// - Indentation level
/// - Pass/fail counts
/// - Expectation state
/// - Shared examples
/// - Context definitions
/// - Before/after hooks
/// - Lazy values
/// - Group stack
/// - Global registries
pub fn clear_bdd_state() {
    // Clear local BDD state
    BDD_INDENT.with(|cell| *cell.borrow_mut() = 0);
    BDD_COUNTS.with(|cell| *cell.borrow_mut() = (0, 0));
    BDD_TOTALS.with(|cell| *cell.borrow_mut() = (0, 0));
    BDD_PENDING_IN_IT.with(|cell| *cell.borrow_mut() = false);
    BDD_SKIP_IN_IT.with(|cell| *cell.borrow_mut() = false);
    BDD_PENDING_BLOCKED.with(|cell| *cell.borrow_mut() = false);
    BDD_BLOCKED_TOTAL.with(|cell| *cell.borrow_mut() = 0);
    BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = false);
    BDD_FAILED_RECORDED_IN_IT.with(|cell| *cell.borrow_mut() = false);
    BDD_EXPECT_PROVISIONAL.with(|cell| *cell.borrow_mut() = false);
    BDD_MATCHER_RAN.with(|cell| *cell.borrow_mut() = false);
    BDD_EXPECT_NEEDS_MATCHER.with(|cell| *cell.borrow_mut() = 0);
    BDD_MATCHER_COUNT.with(|cell| *cell.borrow_mut() = 0);
    BDD_VACUOUS_SUBJECT.with(|cell| *cell.borrow_mut() = None);
    BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = false);
    BDD_FAILURE_MSG.with(|cell| cell.borrow_mut().clear());
    BDD_PROVISIONAL_MSG.with(|cell| *cell.borrow_mut() = None);
    BDD_SHARED_EXAMPLES.with(|cell| cell.borrow_mut().clear());
    BDD_CONTEXT_DEFS.with(|cell| cell.borrow_mut().clear());
    BDD_BEFORE_EACH.with(|cell| *cell.borrow_mut() = vec![vec![]]);
    BDD_AFTER_EACH.with(|cell| *cell.borrow_mut() = vec![vec![]]);
    BDD_AFTER_ALL.with(|cell| *cell.borrow_mut() = vec![vec![]]);
    // Clear hook caches when resetting BDD state
    invalidate_hook_caches();
    BDD_LAZY_VALUES.with(|cell| cell.borrow_mut().clear());
    BDD_RESOURCE_VALUES.with(|cell| cell.borrow_mut().clear());
    BDD_GROUP_STACK.with(|cell| cell.borrow_mut().clear());

    // Clear ignored tests tracking
    BDD_IGNORED_TESTS.with(|cell| cell.borrow_mut().clear());

    // Clear individual test results
    BDD_TEST_RESULTS.with(|cell| cell.borrow_mut().clear());

    // Clear global registries
    BDD_REGISTRY_GROUPS.with(|cell: &BddGroupsCell| cell.borrow_mut().clear());
    BDD_REGISTRY_CONTEXTS.with(|cell: &BddContextsCell| cell.borrow_mut().clear());
    BDD_REGISTRY_SHARED.with(|cell: &BddSharedCell| cell.borrow_mut().clear());
}

/// Get the list of ignored/skipped test names from the current run
pub fn get_ignored_tests() -> Vec<String> {
    BDD_IGNORED_TESTS.with(|cell| cell.borrow().clone())
}

/// Get individual test results: (describe_path, test_name, passed, skipped)
pub fn get_test_results() -> Vec<(String, String, bool, bool)> {
    BDD_TEST_RESULTS.with(|cell| cell.borrow().clone())
}

/// Number of examples counted BLOCKED (environment missing). Each is also one
/// of the skipped entries in `get_test_results`.
pub fn get_blocked_test_count() -> usize {
    BDD_BLOCKED_TOTAL.with(|cell| *cell.borrow())
}

#[cfg(test)]
mod test_result_evidence_tests {
    use super::*;

    #[test]
    fn serializes_authoritative_snapshot() {
        clear_bdd_state();
        BDD_TEST_RESULTS.with(|cell| {
            let mut results = cell.borrow_mut();
            results.push(("group".to_string(), "pass".to_string(), true, false));
            results.push(("group".to_string(), "fail".to_string(), false, false));
            results.push(("group".to_string(), "skip".to_string(), true, true));
        });
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("result.txt");

        write_test_result_evidence(&path);

        assert_eq!(std::fs::read_to_string(path).unwrap(), "simple-bdd-v1\n1\n1\n");
        clear_bdd_state();
    }
}

// Lane C10 regression coverage: the standalone `assert_true`/`assert_false`
// BDD builtins must trust `.?`'s own presence decision instead of
// re-testing the unwrapped payload's truthiness. See
// doc/08_tracking/bug/seed_interp_option_match_falls_through_at_scale_2026-07-18.md
// ("Known follow-up") and N2's `is_condition_present` (interpreter_control.rs).
#[cfg(test)]
mod is_condition_present_tests {
    use super::*;

    fn exists_check_cond() -> Expr {
        Expr::ExistsCheck(Box::new(Expr::Identifier("x".to_string())))
    }

    #[test]
    fn trusts_exists_check_presence_for_falsy_payload() {
        // `assert_true(opt.?)` on `Some(0)` must pass (opt is present).
        let cond = exists_check_cond();
        assert!(is_condition_present(Some(&cond), &Value::Int(0)));
        assert!(is_condition_present(Some(&cond), &Value::Bool(false)));
    }

    #[test]
    fn trusts_exists_check_absence_for_nil() {
        // `assert_false(opt.?)` on `None` must pass (opt is absent).
        let cond = exists_check_cond();
        assert!(!is_condition_present(Some(&cond), &Value::Nil));
    }

    #[test]
    fn falls_back_to_generic_truthy_for_non_exists_check_or_missing_arg() {
        let cond = Expr::Integer(0);
        assert!(!is_condition_present(Some(&cond), &Value::Int(0)));
        assert!(is_condition_present(Some(&cond), &Value::Int(1)));
        // Defensive: no argument expression at all also falls back to
        // generic truthy() rather than panicking.
        assert!(!is_condition_present(None, &Value::Int(0)));
        assert!(is_condition_present(None, &Value::Int(1)));
    }
}

// Last-failure-only regression: two failing expects inside ONE example must
// both survive to the reported failure message, not just the second.
#[cfg(test)]
mod failure_retention_tests {
    use super::*;

    fn reported() -> String {
        BDD_FAILURE_MSG.with(|cell| cell.borrow().summary().unwrap_or_default())
    }

    #[test]
    fn two_failing_expects_in_one_example_both_reported() {
        clear_bdd_state();
        BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
        record_assertion_failure("expected 11 to equal 22".to_string()).unwrap();
        record_assertion_failure("expected 33 to equal 44".to_string()).unwrap();
        let out = reported();
        clear_bdd_state();
        assert!(out.contains("expected 11 to equal 22"), "first failure lost: {out}");
        assert!(out.contains("expected 33 to equal 44"), "second failure lost: {out}");
    }

    #[test]
    fn huge_failure_message_is_bounded() {
        clear_bdd_state();
        BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
        record_assertion_failure(format!("expected {} to contain x", "é".repeat(300_000))).unwrap();
        let out = reported();
        clear_bdd_state();
        assert!(out.len() < 4000, "unbounded failure message: {}", out.len());
        assert!(out.contains("failure message truncated"), "no truncation note: {out}");
    }

    #[test]
    fn failures_are_bounded_with_more_note() {
        clear_bdd_state();
        BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
        for i in 0..20 {
            record_assertion_failure(format!("failure-{i}")).unwrap();
        }
        let out = reported();
        clear_bdd_state();
        assert!(out.contains("failure-0"), "{out}");
        assert!(out.contains("failure-15"), "{out}");
        assert!(!out.contains("failure-16"), "cap exceeded: {out}");
        assert!(out.contains("+4 more"), "missing overflow note: {out}");
    }
}

// skip() inside an `it` body must mark that example skipped (it used to be
// dropped, so the example passed). doc/08_tracking/bug/spec_skip_reported_as_pass_2026-11-19.md
#[cfg(test)]
mod skip_in_example_tests {
    use super::*;

    #[test]
    fn skip_inside_an_example_flags_it() {
        clear_bdd_state();
        BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
        assert!(mark_skip_in_example());
        assert!(BDD_SKIP_IN_IT.with(|cell| *cell.borrow()));
        clear_bdd_state();
        assert!(!BDD_SKIP_IN_IT.with(|cell| *cell.borrow()));
    }

    #[test]
    fn skip_outside_an_example_does_not_flag() {
        clear_bdd_state();
        assert!(!mark_skip_in_example());
        assert!(!BDD_SKIP_IN_IT.with(|cell| *cell.borrow()));
    }

    #[test]
    fn skip_after_failed_expect_does_not_hide_failure() {
        clear_bdd_state();
        BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
        BDD_EXPECT_FAILED.with(|cell| *cell.borrow_mut() = true);
        assert!(mark_skip_in_example());
        assert!(!BDD_SKIP_IN_IT.with(|cell| *cell.borrow()));
        assert!(BDD_EXPECT_FAILED.with(|cell| *cell.borrow()));
        clear_bdd_state();
    }
}

/// `rt_bdd_executed_total() -> i64`: examples executed (passed + failed) so far.
pub(crate) fn rt_bdd_executed_total(_args: &[crate::value::Value]) -> Result<crate::value::Value, CompileError> {
    Ok(crate::value::Value::Int(BDD_TOTALS.with(|cell| {
        let t = cell.borrow();
        t.0 + t.1
    })))
}

/// `rt_bdd_failed_total() -> i64`: examples that failed so far.
pub(crate) fn rt_bdd_failed_total(_args: &[crate::value::Value]) -> Result<crate::value::Value, CompileError> {
    Ok(crate::value::Value::Int(BDD_TOTALS.with(|cell| cell.borrow().1)))
}

/// `rt_bdd_record_result(passed: bool)`: lets the pure-Simple runner (spec.spl's
/// own `_execute_it`) feed the same cumulative counter the intrinsics feed.
pub(crate) fn rt_bdd_record_result(args: &[crate::value::Value]) -> Result<crate::value::Value, CompileError> {
    let passed = match args.first() {
        Some(crate::value::Value::Bool(b)) => *b,
        Some(crate::value::Value::Int(i)) => *i != 0,
        _ => false,
    };
    BDD_TOTALS.with(|cell| {
        let mut t = cell.borrow_mut();
        if passed { t.0 += 1 } else { t.1 += 1 }
    });
    Ok(crate::value::Value::Nil)
}

#[cfg(test)]
mod totals_tests {
    use super::*;
    use crate::value::Value;

    #[test]
    fn totals_accumulate_and_survive_count_reset() {
        clear_bdd_state();
        rt_bdd_record_result(&[Value::Bool(true)]).unwrap();
        rt_bdd_record_result(&[Value::Bool(false)]).unwrap();
        // The per-describe reset must not touch the cumulative totals.
        BDD_COUNTS.with(|cell| *cell.borrow_mut() = (0, 0));
        assert!(matches!(rt_bdd_executed_total(&[]).unwrap(), Value::Int(2)));
        assert!(matches!(rt_bdd_failed_total(&[]).unwrap(), Value::Int(1)));
        clear_bdd_state();
        assert!(matches!(rt_bdd_executed_total(&[]).unwrap(), Value::Int(0)));
    }
}

#[cfg(test)]
mod dsl_name_tests {
    /// `BDD_DSL_NAMES` gates the caller-shadowing rule; every quoted arm name
    /// of `eval_bdd_builtin` must be listed, or a spec's own same-named
    /// function would be intercepted again (seed_same_name_fn_binding_2026-11-27).
    #[test]
    fn bdd_dsl_names_cover_builtin_arms() {
        let src = include_str!("bdd.rs");
        let start = src.find("pub(super) fn eval_bdd_builtin(").unwrap();
        let body = &src[start..];
        let body = &body[..body.find("        _ => Ok(None),").unwrap()];
        for line in body.lines() {
            let t = line.trim_start();
            if line.starts_with("        \"") && t.contains("=>") {
                let arms = &t[..t.find("=>").unwrap()];
                for name in arms.split('|').map(|s| s.trim().trim_matches('"')) {
                    assert!(super::is_bdd_dsl_name(name), "BDD arm `{name}` missing from BDD_DSL_NAMES");
                }
            }
        }
    }
}

/// Message to print for an example whose body errored. A failing assertion
/// (`fail("msg")`, which records the failure and evaluates to nil) can make a
/// `-> T` helper trip the non-optional nil-return contract; that contract error
/// is a consequence of the recorded failure, so the recorded message is the one
/// worth reporting.
fn err_report_message(err_text: String, recorded: Option<String>) -> String {
    match recorded {
        Some(msg) if err_text.contains("nil is forbidden by the non-optional return contract") => msg,
        _ => err_text,
    }
}

#[cfg(test)]
mod fail_nil_mask_tests {
    use super::*;

    const NIL_ERR: &str = "nil is forbidden by the non-optional return contract of 'freeze_compile_snapshot'";

    #[test]
    fn recorded_fail_message_replaces_nil_contract_error() {
        clear_bdd_state();
        BDD_INSIDE_IT.with(|cell| *cell.borrow_mut() = true);
        record_assertion_failure("unimplemented oracle".to_string()).unwrap();
        let recorded = if BDD_EXPECT_FAILED.with(|c| *c.borrow()) {
            BDD_FAILURE_MSG.with(|c| c.borrow().summary())
        } else {
            None
        };
        clear_bdd_state();
        assert_eq!(err_report_message(NIL_ERR.to_string(), recorded), "unimplemented oracle");
    }

    #[test]
    fn nil_contract_error_kept_without_recorded_failure() {
        assert_eq!(err_report_message(NIL_ERR.to_string(), None), NIL_ERR);
    }

    #[test]
    fn unrelated_error_never_replaced() {
        let other = "undefined variable x".to_string();
        assert_eq!(err_report_message(other.clone(), Some("unimplemented oracle".to_string())), other);
    }
}
