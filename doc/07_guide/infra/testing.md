# Testing Guide

Complete guide to testing in Simple: the SPipe BDD framework, matchers, mocking, fixtures, context sharing, test database, platform organization, and test policy.

---

## Table of Contents

1. [SPipe Framework](#spipe-framework)
2. [BDD DSL Syntax](#bdd-dsl-syntax)
3. [Matchers Reference](#matchers-reference)
4. [Hooks](#hooks)
5. [Fixtures and Setup](#fixtures-and-setup)
6. [Context Sharing](#context-sharing)
7. [Shared Examples](#shared-examples)
8. [Tags and Filtering](#tags-and-filtering)
9. [Gherkin-Style Syntax](#gherkin-style-syntax)
10. [Mocking](#mocking)
11. [Test Helpers](#test-helpers)
12. [Test Policy and Levels](#test-policy-and-levels)
    - [HAL and Runtime Tests through Simple](#hal-and-runtime-tests-through-simple)
13. [Test Database](#test-database)
14. [Platform Organization](#platform-organization)
15. [Runner and CLI](#runner-and-cli)
16. [UI System Testing](#ui-system-testing)
17. [Best Practices](#best-practices)
18. [Troubleshooting](#troubleshooting)

---

## SPipe Framework

SPipe is a BDD (Behavior-Driven Development) testing framework for Simple, inspired by RSpec. It combines executable tests with embedded markdown documentation via triple-quoted strings.

### Quick Start

```simple
use std.spec.*

describe "Calculator":
    context "addition":
        it "adds two numbers":
            expect(2 + 2).to_equal(4)

        it "adds negatives":
            expect(5 + (-3)).to_equal(2)
```

Run tests:

```bash
simple test                           # Run all tests
simple test path/to/spec.spl          # Run specific test
simple test --tag slow                # Run tests with tag
```

### File Structure

Test files follow these patterns:
- `*_spec.spl` -- BDD spec files (preferred)
- `*_test.spl` -- Test files

Directory discovery excludes files below a directory named `fixtures` unless
the requested directory is itself inside that fixture tree. Fixtures may
contain deliberately failing controls used by another test; those controls are
not independent suite failures or in-development tests. The runner reports the
number excluded by this convention. Explicitly naming a fixture directory or
source file keeps its normal execution and failure behavior. This rule applies
to both filesystem walks and cached manifests, including on Windows.

Directory layout:

```
test/
  unit/           # Fast, isolated tests
  integration/    # Module boundary tests
  system/         # End-to-end tests
  feature/        # CLI/tool and language feature tests
  shared/         # Cross-platform tests (host + baremetal)
```

### Test Pyramid

- **Unit** -- Fast, isolated tests for internal behavior (private functions, pure logic)
- **Integration** -- Validates public functions and module boundaries
- **System** -- End-to-end flows with realistic environment

---

## BDD DSL Syntax

### describe

Creates a top-level example group:

```text
describe "UserService":
    it "creates a user":
        val user = UserService.create("alice")
        expect(user.name).to_equal("alice")
```

### context

Creates nested groups for different scenarios:

```simple
describe "User":
    context "when logged in":
        it "shows dashboard":
            # test code

    context "when logged out":
        it "shows login form":
            # test code
```

### it

Defines a single test example:

```simple
describe "Array":
    it "returns length":
        expect([1, 2, 3].len()).to_equal(3)

    it "can be empty":
        expect([].is_empty()).to_equal(true)
```

### skip

Skip a test temporarily:

```text
describe "Feature":
    skip "pending implementation":
        nil
```

### SPipe Document Format

Embed markdown documentation in test files using triple-quoted strings. The `simple spipe-docgen` command extracts these blocks and generates markdown documentation in `doc/06_spec/`.

New or updated scenario specs use modern SSpec only:
`use std.spec.*`, `describe`, `it`, `step`, `expect`, and built-in matchers.
Use direct value assertions; do not add Given/When/Then helper flows,
boolean-wrapper assertions, placeholder passes, or silent missing-evidence
branches.

Optional metadata fields `**Artifacts:**`, `**Screenshots:**`, `**TUI Captures:**`, and `**Logs:**` let a spec publish evidence links into the generated markdown. List multiple items inline with `;` or `,`, or place them on bullet lines directly below the field.
UI-facing specs must capture visible state when practical: GUI screenshots or rendered-image captures go under `doc/06_spec/image/<spec-relative-path>/`; TUI text/ANSI captures, logs, JSON summaries, and other non-image artifacts go under `build/test-artifacts/<spec-relative-path>/`.
The Rust diagnostic driver's scenario directories retain short readable names.
Long names use a bounded readable prefix plus a digest; consult the manifest
for complete group and scenario names. A warning that artifact writing failed
does not explain or replace the recorded test assertion outcomes.
Interactive GUI specs must also use actual GUI access when available. Prefer `ui_access_snapshot`, `ui_access_surface`, `ui_access_find`, `ui_access_act`, `ui_access_history`, `ui_access_observe`, `ui_access_state`, or adapter wrappers such as `simple play wm-text-*` and `play_wm_text_*` to locate a real surface, perform the action, and assert the resulting state. Screenshots prove visual evidence; they do not replace interaction coverage.
SGTTI evidence is test/debug-only. Production entrypoints must not import `std.ui_test.sgtti`, `SgttiTestDriver`, or SGTTI capture builders unless the feature is explicitly a debug/test surface. When SGTTI is compile-time disabled or absent, the normal product path must have no snapshot construction, polling, capture allocation, or dispatch overhead. Add an import-boundary system spec beside any new SGTTI-backed UI evidence.
After adding or moving a UI-facing app feature spec, run `test/03_system/app/testing/feature/ui_sspec_evidence_audit_spec.spl`. That audit verifies the critical UI SSPEC lane has executable specs, mirrored generated manuals under `doc/06_spec/03_system/app/...`, and concrete UI evidence markers.
The generated Evidence section renders a compact category summary plus per-category tables. Image paths in `**Screenshots:**` and `**TUI Captures:**` are embedded as Markdown images, and text TUI captures are embedded in details blocks when the file exists.
For CI/publication, use `simple spipe-docgen ... --output doc/06_spec` so generated specification docs stay in the numbered documentation tree required by `FILE.md`. The `simple test --doc` flow writes summary pages to `doc/08_tracking/test/test-spec.md` and `doc/08_tracking/test/test-spec.html`, and also regenerates SPipe docs under `doc/06_spec/` for the specs that were executed. Evidence roots stay separate: screenshots under `doc/06_spec/image/` and non-image evidence under `build/test-artifacts/`.

Evidence-producing scenarios persist a validated versioned manifest at
`build/test-artifacts/<spec-relative-path>/evidence.sdn`. The manifest owns
status, freshness, provenance, integrity, and artifact links. Generated
manuals may embed bounded text, still, motion, inert HTML, and decoded
protocol evidence, but they must preserve accessible summaries and must never
derive `live-pass` from prose or an unvalidated artifact. See
[`Evidence Showcase`](../app/spipe/evidence_showcase.md).

```simple
"""
# Feature Name Specification

**Status:** Complete | In Progress | Draft
**Feature IDs:** #XXX
**Keywords:** keyword1, keyword2

## Overview
Brief description.
"""

describe "Feature":
    """
    ## Feature Category
    Detailed description for this section.
    """

    context "when condition":
        it "does expected behavior":
            expect(true).to_equal(true)
```

Status values: `Stable`, `Implementing`, `Draft`, `Planned`.

---

## Matchers Reference

**Built-in matchers only.** Do not use custom matchers.

### Equality and Identity

```text
expect(value).to_equal(expected)     # Equality
expect(obj).to_be(same_obj)          # Identity
expect(result).to_be_nil()           # Nil check
```

### Comparison

```simple
expect(5).to_be_greater_than(3)
expect(3).to_be_less_than(5)
```

### Collection and String

```simple
expect([1, 2, 3]).to_contain(2)
expect("hello world").to_contain("world")
expect("hello").to_start_with("hel")
expect("hello").to_end_with("lo")
```

### Boolean

Use `to_equal(true)` -- not `to_be_true()`.

```text
expect(user.is_valid()).to_equal(true)
```

### Panics

`expect_panic(block)` runs the block, catches a `panic(...)` raised anywhere
below it, and returns the panic message (without the `panic: ` prefix); the
example then continues. `expect_panic_with(block, fragment)` also requires
the message to contain `fragment`. Use them for panic-only branches
(capacity and invariant panics in containers) so those branches get a real
test and stay in the coverage denominator.

```text
use std.spec.{expect_panic, expect_panic_with}

it "rejects an unknown algorithm":
    val base: AdaptiveMap<i64, text> = AdaptiveMap.new()
    val msg = expect_panic(fn(): AdaptiveMap.attributed(base, "bogus"))
    expect(msg).to_equal("unknown collection algorithm: bogus")
    expect_panic_with(fn(): probe(0), "invariant broken")
```

- A block that completes normally fails the example
  (`expected the block to panic, but it completed normally`).
- Only panics are caught. Any other error inside the block, such as an
  undefined name, still fails the example, so a typo cannot pass as a panic.
- A caught panic leaks no harness state: later expectations in the same
  example, `after_each`, later examples and nested groups run normally, and a
  failure recorded before the panic still fails the example. Side effects the
  block made before panicking are kept for class instances; a `me` mutation
  of a value-type (struct) receiver made before the panic is lost, because
  the panic skips the write-back of the receiver copy.
- A panic raised while evaluating a call argument (`map.insert(make_key())`)
  is caught too: panics are matched by their error code (seed `E3017`,
  `codes::PANIC`) or the `panic_message` field (self-hosted), never by
  message text, so an error that only says `panic:` is not caught.
- Not covered: actor, fiber or async-task state after a caught panic. A panic
  inside an actor or scheduled task is not routed through the boundary.
- Lanes: the catch is `spec_catch_panic`, intercepted by the seed interpreter
  (`interpreter_call/bdd.rs`) and the self-hosted HIR interpreter
  (`interpreter_calls.spl`). A natively compiled spec has no catch boundary:
  the panic still exits the process, which fails the run instead of passing
  it. There is no new `rt_*` symbol.
- Spec: `test/01_unit/lib/std/spec/expect_panic_spec.spl`.

---

## Hooks

| Hook | Scope | Runs |
|------|-------|------|
| `before_each:` | per example | outer -> inner |
| `after_each:` | per example | inner -> outer |
| `before_all:` | per group | once, outer -> inner |
| `after_all:` | per group | once, inner -> outer |

```text
describe "Database":
    before_each:
        setup_database()

    after_each:
        cleanup()

    it "inserts records":
        # test with db available
```

---

## Fixtures and Setup

### Lazy Fixtures

Memoized once per example:

```text
context "with user":
    given_lazy :user, \:
        { name: "Alice", id: 42 }

    it "accesses user":
        expect(user.name).to_equal("Alice")
```

### Named Eager Setup

Runs before each example (not memoized):

```text
context "complex setup":
    given :db_connect, \:
        database.connect()

    it "has setup":
        expect(true)
```

### Unnamed Eager Setup

```text
context "setup":
    given:
        setup_database()

    it "works":
        expect(true)
```

### Fixture Types and BDD Pattern

| Type | Syntax | BDD Role | Timing |
|------|--------|----------|--------|
| Unnamed eager | `given { ... }` | When (setup) | Before each example |
| Named eager | `given :name, \: ...` | When (named action) | Before each example |
| Named lazy | `given_lazy :name, \: ...` | Given (state) | Per example (memoized) |

Execution order: lazy fixtures memoized, then named `given` blocks in order, then unnamed `given` blocks, then `it` block. Fresh state for each example.

### Inline Lazy Fixtures

`given_lazy` works in both `context_def` definitions and regular `context` blocks:

```text
describe "User Service":
    context "with authenticated user":
        given_lazy :user, \:
            { id: 42, email: "user@example.com", role: "admin" }

        it "has user email":
            expect(user.email).to_equal("user@example.com")
```

---

## Context Sharing

Define reusable setup groups that can be referenced across multiple test suites.

### Define a Reusable Context

```simple
context_def :as_admin:
    given_lazy :user, \:
        create(:user, :admin)
```

### Reference a Context

```text
describe "AdminDashboard":
    context :as_admin:
        it "shows admin panel":
            expect(page.has_selector(".admin-panel"))
```

### Compose Multiple Contexts

```text
context_compose :as_admin, :with_database:
    it "loads from database":
        expect(user.data.is_persisted())
```

### Sequential Given Blocks

Combine context references and variable definitions in a single `given:` block:

```text
describe "Integrated Setup":
    context "with sequential given block":
        given:
            given :db_setup
            given :user_data
            let user_key = "user_" + user.id.to_string()

        it "has derived variables":
            expect(user_key).to_equal("user_42")
```

### When to Use context_def vs Inline

| Scenario | Use |
|----------|-----|
| Fixtures used in 1 test suite | Inline `given_lazy` |
| Fixtures used in 3+ test suites | `context_def` + `context :name` |
| Complex setup with multiple steps | `context_def` + `given` |
| Composing fixtures | `context_compose` |

---

## Shared Examples

Reuse test examples across multiple contexts:

```text
shared_examples "a collection":
    it "has a length":
        expect(subject.len()).to_be_greater_than(0)

describe "Array":
    val subject = [1, 2, 3]
    it_behaves_like "a collection"
```

---

## Tags and Filtering

### Adding Tags

```text
# @slow
# @integration

describe "SlowTest":
    it "takes time":
        sleep(1000)
```

Or with decorator: `#[tag("slow")]`

### Running Tagged Tests

```bash
simple test --tag slow           # Run only @slow tests
simple test --tag integration    # Run only @integration tests
```


### `@tag:in-development` — work that is expected to fail

**Status (verified against `origin/main` @ `3ccf808f6f2`, 2026-08-23): the tag
NAME and its policy are settled here; the runner enforcement is still landing in
sibling lanes. Do not read the "Runner behaviour" table below as already-shipped
behaviour — the "Verified today" column is the only part backed by code at
origin.**

An in-development test is one written *ahead of* the implementation it
describes. It is a real, honest specification of behaviour that does not work
yet. Marking it tells the suite: *this failure is known, intended, and owned* —
so the whole-suite run stays a meaningful signal instead of a wall of noise that
everyone learns to ignore.

#### Marking a spec

Add the tag as a plain comment line in the spec header, the same shape as the
other `# @…` header directives:

```text
# @tag:in-development
# Tracks: doc/08_tracking/todo/... (or a bug record / plan row)

describe "Widget reflow":
    it "reflows on resize":
        expect(reflow(box, 800)).to_equal(expected)   # fails until reflow lands
```

Every in-development spec MUST name what it is waiting on — a TODO id, bug
record, or plan row — on the line after the tag. A tag with no owner and no
tracking link is indistinguishable from a hidden regression, which is exactly
what this tag must never become.

#### What the tag guarantees

| Guarantee | Meaning | Verified today |
|---|---|---|
| Expected to FAIL | A red result is the *normal* state; it is not an incident | policy only |
| SKIPPED in whole-suite runs | `bin/simple test` with no path does not execute it, so it cannot turn the suite red | enforced (2026-10-19): `classify_in_development` in `src/lib/nogc_sync_mut/spec/in_development.spl`, applied per file by `in_development_adjust` in `src/app/test_runner_new/test_runner_main.spl` |
| COUNTED in the summary | The runner summary reports the in-development count, so the debt is visible, never invisible | enforced: `in_development_summary_line` printed by `test_runner_main.spl`; each `SPEC FILE VERDICT:` line carries `in_development=<n>` |
| Listable | `simple test --tag in-development` selects exactly these specs | enforced: `content_has_tag` in `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl` matches the `# @tag:in-development` header (pinned by `test/01_unit/app/test_runner_new/tag_filter_header_spec.spl`); on an explicit path a non-matching `--tag` is an empty selection (exit 4), not a run |

Two things follow from "counted, not hidden": the count is a **debt figure that
is supposed to go down**, and a suite whose in-development count is rising
without matching tracking rows is a process failure, not a green run.

Note that the pure-Simple runner (`src/app/test_runner_new/test_runner_single.spl`)
parses exactly two header directives today — `# @di_test` and `# @exec_limit <N>`
— and no `@tag:` directive at all. `@tag:qemu` is recognised only by the Rust
seed's timeout-budget scanner (`execution.rs:95`). So until the sibling lanes
land, writing `# @tag:in-development` documents intent but changes nothing at
runtime: **the spec still runs and still fails.** Do not claim otherwise in a
report.

#### Promoting a spec when it starts passing

1. Run it directly: `bin/simple test path/to/foo_spec.spl`.
2. If it passes, **delete the `# @tag:in-development` line and the tracking
   line** in the same commit as the implementation change that made it pass.
3. Close the TODO / bug row it named.
4. Never leave a passing spec tagged. A tag that no longer describes the spec is
   the same failure mode as a stale ratchet baseline: it silently stops meaning
   anything, and the count stops being a debt figure.

#### What this tag must NOT be used for

This is the whole point of the tag having a narrow definition. It is **not** a
general mute button.

- **Never** to silence a regression. If a spec used to pass and now fails, that
  is a regression: fix it or revert. Tagging it converts a loud, actionable
  failure into a line in a debt counter, and it will not come back.
- **Never** to get a red suite green before a landing, or to make a deadline.
- **Never** on a spec whose failure you have not diagnosed. "It fails and I
  don't know why" is not in-development; it is an unfiled bug.
- **Never** for environmental unavailability — no GPU, no board, no network.
  That is `skip(name, reason)` / `pending(name)` (`src/lib/gc_async_mut/spec/__init__.spl:40-43`)
  followed by `return`, not this tag. Do not return or only print a `skip: ...` text: no runner
  sees it and the example counts as passed (`check-spec-vacuity.shs` refuses the returned form).
- **Never** as a substitute for deleting a spec that describes behaviour nobody
  intends to build. Delete it.

The distinction in one line: **in-development means the code is missing;
everything else means the test or the environment is wrong.** Only the first is
this tag's business.

### `BLOCKED` — the environment is missing (2026-11-12)

An example that cannot run on this host because a server, fixture config,
helper binary or credential is absent is **BLOCKED**: counted, visible, never a
pass, never `OK`, and never a bare failure. Two authored forms are recognised:

| Spec writes | Child prints | Counted as |
|---|---|---|
| `pending("BLOCKED: <reason>")` | `it BLOCKED: <reason> ... pending` | blocked |
| an example that fails with `Err("precondition: <reason>")` | `✗ <name>` then `precondition: <reason>` | blocked |

Use the `precondition:` prefix **only** when the real cause is a missing
environment (unset/relative `SMUX_*_TEST_CONFIG`, no `/bin/sh`, no live server).
A malformed fixture the operator did provide, or a product defect, is a plain
failure.

File verdict rules (`verdict_outcome_token`, `src/app/test_daemon/light_protocol.spl`):

- any real failure → `outcome=ERROR` (a blocked example never hides a failure);
- otherwise any blocked example → `outcome=BLOCKED`, also when other examples passed;
- the verdict line carries `blocked=<n>` beside `in_development=<n>`, and a
  `SPEC FILE BLOCKED: <path> blocked=<n> reason=<first reason>` line follows it;
- `Results:` appends `, <n> blocked` and the summary prints `Blocked: <n>` and
  `BLOCKED <path>: <reason>` instead of `PASS`;
- **exit code 6** (`TestRunOutcome.BlockedScenario`) — distinct from pass (0),
  failure (1) and unverified (5), so each gate decides how to treat it;
- `test_db.sdn` records the row as status `blocked` and `test_result.md` has a
  `Blocked (environment missing)` row.

The Rust seed's single-file runner prints the same field
(`... skipped=<n> blocked=<n> dropped=<n>`, `outcome=BLOCKED`, exit 6). When an
older seed child prints no `outcome=BLOCKED`, the pure-Simple runner adds its
own BLOCKED verdict line after the child's, and the last verdict line is the
authoritative one. Pinned by `test/01_unit/app/test_daemon/blocked_outcome_spec.spl`.

---
## Gherkin-Style Syntax

Simple supports Gherkin-style BDD for system tests:

```text
examples addition:
    """Test data for addition"""
    a    b    result
    1    2    3
    10   20   30

feature Basic Calculator:
    scenario outline Adding two numbers:
        given fresh calculator:
        when add <a>:
        when add <b>:
        then value is <result>:
        examples addition:
```

Keywords: `examples`, `feature`, `scenario`, `scenario outline`, `given`, `when`, `then`, `and_then`.

---

## Mocking

**Library:** `std.testing.mock`

The mock library provides test doubles for verifying interactions with dependencies. It includes call tracking, verification, conditional returns, async mocking, and advanced scheduling.

### Basic Mock

```text
import std.testing.mock as mock

val save_mock = mock.create_mock("save_user")
save_mock.record_call(["user123", "Alice"])

expect(save_mock.was_called())
expect(save_mock.call_count()).to_equal(1)
expect(save_mock.was_called_with(["user123", "Alice"]))
```

### MockBuilder with Return Values

```text
val mock = mock.MockBuilder.new("get_user")
    .returns(["Alice", "Bob", "Charlie"])

match mock.next_return_value():
    Some(v): print v  # "Alice"
    None: print "No more values"
```

### Mock Registry

Manage multiple mocks:

```text
val registry = mock.MockRegistry.new()
registry.register("save", save_mock)
registry.register("load", load_mock)
registry.reset_all()
```

### Conditional Returns

```text
val cond = mock.ConditionalReturns.new()
cond.add_condition(\args: args[0] == "admin", "admin_data")
cond.add_condition(\args: args[0] == "user", "user_data")
cond.set_default("guest_data")
```

### Behavior Sequences (State Machines)

```text
val seq = mock.BehaviorSequence.new("disconnected")
seq.add_state("disconnected", "connecting...", Some("connecting"))
seq.add_state("connecting", "connected!", Some("connected"))
seq.add_state("connected", "ready", nil)
```

### Protocol Mock (Trait-like Interfaces)

```text
val proto = mock.ProtocolMock.new()
proto.mock_method("authenticate", ["user", "pass"], "token_123")
val token = proto.record_method_call("authenticate", ["user", "pass"])
```

### Async Mocking

```text
val async_mock = mock.AsyncMock.new("api_call")
async_mock.set_delay(100)
async_mock.set_return_values(["response1"])
val result = async_mock.record_async_call(["request"])
```

### Scheduling Utilities

- **TaskScheduler** -- Priority-based task execution
- **RetryPolicy** -- Configurable retry with backoff (exponential, linear)
- **RateLimiter** -- Simulate API rate limiting
- **TimeoutController** -- Handle async operation timeouts
- **Debouncer / Throttler** -- Control call frequency

### Mocking Best Practices

- Mock external dependencies only (database, HTTP, filesystem), not internal logic
- Use descriptive mock names: `mock.create_mock("user_repository.save")`
- Verify behavior, not implementation details
- Reset mocks between tests or create fresh instances
- Use `MockRegistry` for tests with many mocks

### Limitations

- No automatic mocking -- you must call `record_call()` manually
- Arguments stored as strings -- ensure consistency
- No trait object support -- use dependency injection to pass mocks

---

## Test Helpers

### Assertion Helpers

```text
import testing

testing.assert_eq(actual, expected, "message")
testing.assert_ne(actual, unexpected, "message")
testing.assert_true(condition, "message")
testing.assert_false(condition, "message")
val value = testing.assert_some(option, "message")
testing.assert_none(option, "message")
val value = testing.assert_ok(result, "message")
val error = testing.assert_err(result, "message")
```

### Collection Helpers

```text
testing.assert_contains(list, item, "message")
testing.assert_not_contains(list, item, "message")
testing.assert_empty(list, "message")
testing.assert_len(list, expected_length, "message")
```

### Timing Helpers

```text
val (result, elapsed_micros) = testing.measure_time(\:
    expensive_operation()
)

val result = testing.assert_fast(
    \: query_database(),
    100000,  # 100ms limit
    "Query should complete in 100ms"
)
```

### Fixture Helpers

```text
testing.with_cleanup(
    \: create_resource(),      # Setup
    \r: cleanup_resource(r),   # Teardown (runs even on failure)
    \r: test_resource(r)       # Test
)

val result = testing.with_timeout(
    \: potentially_slow_operation(),
    5.0,  # 5 second timeout
    "Operation timed out"
)
```

### Spy Helpers

```text
val spy = testing.create_spy("function_name")
spy.record_call(["arg1", "arg2"])
testing.assert_called(spy, 3)
testing.assert_called_with(spy, ["arg1", "arg2"])
```

---

## Test Policy and Levels

### Test Levels

| Level | Mock Policy | Coverage Metric | Threshold |
|-------|-------------|-----------------|-----------|
| **Unit** | All mocks allowed | Branch, Condition | 100% |
| **Integration** | HAL-only mocks | Public function touch | 100% |
| **System** | No mocks | Public class/struct touch | 100% |
| **Environment** | HAL/External/Lib mocks | Branch, Condition | 100% |

### HAL and Runtime Tests through Simple

Write HAL behavior tests in Simple wherever the contract is reachable, using
modern SSpec (`use std.spec.*`, outcome-named `it`, `step`, direct `expect`
assertions, and scenario documentation). Run the focused `*_spec.spl` through
the selected self-hosted `simple test` runner. A HAL implementation written in
C does not by itself require a C test harness.

Choose the boundary according to what the scenario proves:

| Contract under test | Preferred Simple boundary |
|---------------------|---------------------------|
| Application-visible host behavior | Import the production SOSIX/HAL facade used by its callers. |
| Runtime ABI, provider error, or low-level operation absent from the facade | Import the existing FFI owner, or declare the exact backed `extern fn rt_*` in the focused test. |
| Private C state, unsafe fault injection, or target behavior unavailable through Simple | Use a bounded supporting C/target harness for that gap, with its limitation recorded. |

For a facade example, inspect
[`time_spec.spl`](../../../test/01_unit/lib/nogc_async_mut/sosix/time_spec.spl):
it calls production SOSIX time operations and asserts clock ordering and
deadline values. For provider selection, inspect
[`io_uring_file_driver_spec.spl`](../../../test/01_unit/lib/nogc_async_mut/sosix/io_uring_file_driver_spec.spl):
it requires Linux and the selected `io_uring` backend before checking native
I/O. These are source examples, not claims that those tests passed on the
current machine. Hosted `std.*.sosix` modules and SimpleOS-internal
`src/os/sosix/**` are different execution environments; select the one the
production caller actually uses.

**Direct runtime FFI is available from Simple.** For example, the existing
runtime integration spec declares
`extern fn rt_file_copy_create_excl_no_follow(source: text, destination: text) -> bool`.
Before using any `rt_*`, inspect its authoritative declaration and provider,
including integer widths, text/byte representation, ownership and cleanup.
Confirm that the exact selected runtime exports/links it in native mode or
registers it in interpreter mode; a declaration alone does not provide an
implementation. Keep this exception inside the focused test/FFI owner; it does
not relax the product-code facade rule. Assert observable results such as
returned errors, bytes, handle lifetime, and effects; importing a symbol or
matching its source text does not prove the HAL behavior.

**Make host and mode requirements explicit.** Select native execution for a
native-provider claim (for a runner supporting it, `<runtime> test <spec>
--mode=native`). Confirm the actual backend and linked provider rather than
inferring them from the flag. Interpreter emulation can supply diagnostic or
interpreter-contract evidence, but cannot qualify a native HAL implementation.
Put host/capability admission before the affected operations. An unavailable
host is an explicit `UNRUN`/`UNSUPPORTED` matrix row; a required row remains
incomplete. If a selected supported-host acceptance cannot obtain its required
provider, fail that acceptance. Never return early, print `SKIP`, substitute a
fallback provider, or assert a constant while allowing the enclosing example
to count as a native PASS. A printed skip message does not update runner counts.

**Retain execution evidence.** Record the source revision, command, host/target,
mode/provider, resolved compiler and runtime capsule/library paths and hashes,
and exit status with the final executed/passed/failed/skipped counts. Check
artifact identity before and after the run. Require the intended examples to
execute, with nonzero counts and no hidden matcher failure; file loading,
compilation, or exit zero alone is insufficient. Missing externs, runner
crashes, absent summaries, or identity drift leave the lane unverified. When
the spec launches another compiler, honor `SIMPLE_SPEC_COMPILER` and
`SIMPLE_SPEC_RUNTIME_PATH`; record the artifact actually launched. Diagnose
with the existing qualified runtime and bounded probes; this procedure does
not require a bootstrap rebuild.

Keep C-harness receipts separate from Simple example counts. Document the
specific inaccessible contract, retain the harness command/artifact/result,
and leave any required Simple integration coverage unverified until it runs.
A wrapper that merely shells out to a C probe is supporting evidence, not
proof that Simple called the HAL correctly. When the boundary becomes
reachable, add the behavioral assertion to the Simple scenario.

### Coverage Data Strategy

- **Overall (UT)**: Merges all levels (UT+IT+ST+ENV) for branch/condition metrics
- **IT**: Keeps own raw data for public function coverage
- **ST**: Keeps own raw data for class/struct method coverage

### Running by Level

```bash
simple test --unit          # test/01_unit/
simple test --integration   # test/02_integration/
simple test --system        # test/03_system/
simple test --all           # entire test/
```

### Advanced Test Layers (opt-in)

| Layer | Flag | Purpose |
|-------|------|---------|
| Fuzz | `--fuzz` | Random input crash testing |
| Resilience | `--chaos` | Resource failure recovery |
| Deployment | `--deploy` | Fresh install validation |
| Security | `--security` | Sandbox escape detection |

---

## Test Database

The test database (`doc/08_tracking/test/test_db.sdn` + `test_db_runs.sdn`) provides persistent storage for test execution data, timing statistics, and run history.

A full SPipe sweep may write feature observations and generated feature evidence
under `build/tracking/spipe/`. Neither the pure-Simple nor bootstrap test
runner rewrites `doc/08_tracking/feature/feature_db.sdn` or its canonical
workflow pages. A test failure, a missing spec, and a test pass are not
feature lifecycle transitions. Regenerate workflow pages explicitly with
`bin/simple feature-gen` after a reviewed tracker update.

### Key Operations

```text
use app.test_runner_new.test_db_core.TestDatabase

val db = TestDatabase.load().unwrap()

db.update_test_result(
    test_name: "my_test",
    test_file: "test/my_spec.spl",
    suite_name: "My Suite",
    category: "unit",
    status: TestStatus.Passed,
    duration_ms: 42.5
)

db.save()
```

### Safety Mechanisms

- **File locking** with PID-based lock and 10-second timeout
- **Atomic writes** via temp file + rename
- **Automatic backups** before each write
- **Window capping** keeps only 10 most recent timing samples per test

### Recovery

```bash
# Restore from backup
cp doc/08_tracking/test/test_db.sdn.bak doc/08_tracking/test/test_db.sdn

# Clean up stale runs
simple test --cleanup-runs

# Prune old history
simple test --prune-runs=100
```

---

## Platform Organization

Tests are classified by platform compatibility:

| Tier | Tag | Directory | Runs On | Skip Condition |
|------|-----|-----------|---------|---|
| **Shared/Core** | `# @platform: all` | `test/shared/` | Host + Baremetal | — |
| **Host-only** | *(no tag)* | `test/01_unit/`, `test/02_integration/` | Host only | — |
| **Notebook lanes** | `# @notebook_lane: cuda\|vulkan\|remote` | `test/01_unit/lib/notebook/`, `test/02_integration/app/tools/notebook/`, `test/03_system/tools/jupyter/` | Host (SKIP-clean without lane) | Lane unavailable or blocked |
| **Baremetal-only** | `# @platform: baremetal` | `test/baremetal/` | Baremetal only | — |

### Shared Test Requirements

A test is shared (`# @platform: all`) when it has zero imports, uses only built-in `describe`/`context`/`it`/`expect` matchers, uses only core language features, and does NOT use file I/O, networking, threading, or timers.

### Host-OS Platform Tags

A spec that can only run on one host OS declares it in its header:

| Tag | Runs on host |
|-----|--------------|
| `# @platform: windows` | Windows |
| `# @platform: macos` | macOS |
| `# @platform: linux` | Linux |
| `# @platform: freebsd` | FreeBSD |
| `# @platform: unix` | any non-Windows host |

- Several OS tags (separate lines or `linux, freebsd`): runs if ANY matches.
- Mixed with mode tags (`native`, `interpreter`, ...): BOTH must match. Mode
  tags filter at discovery; OS tags never filter silently.
- On a non-matching host the file is NOT run and is COUNTED: per-file
  `PLATFORM SKIP <path> (platform: requires os=..., host=...)`, a
  `skipped=1 reason=platform-os-mismatch` suffix on its `SPEC FILE VERDICT:`
  line, and a `Platform-skipped: <n> file(s)` summary row. An explicitly named
  file on the wrong host is skipped the same way and exits 0.
- Host name comes from `std.io_runtime.host_os()`; rules live in
  `src/lib/nogc_sync_mut/spec/platform_os.spl`
  (spec: `test/01_unit/lib/spec/platform_os_tag_spec.spl`).
- Do not tag specs that pick a shell per host and pass everywhere.
- Implemented identically in every lane: the full runner
  (`test_runner_main.spl`), the single-file/directory lane `bin/simple test
  <file>` dispatches to (`test_runner_single.spl`), and the Rust seed runner
  (`SIMPLE_TEST_RUNNER_RUST=1`, `driver/src/cli/test_runner/runner.rs`).

### Runtime Skip Helpers

```text
# @platform: all
describe "Cross-platform math":
    it "basic addition":
        expect(1 + 1).to_equal(2)

    only_on_baremetal "semihost output":
        expect(true).to_equal(true)

    skip_on_baremetal "file write":
        expect(true).to_equal(true)

    only_on_arch "riscv32", "CSR addresses":
        expect(0x300).to_equal(0x300)
```

Available helpers: `skip_on_baremetal`, `only_on_baremetal`, `skip_on_remote`, `only_on_remote`, `only_on_arch`, `skip_on_arch`.

---

## Runner and CLI

### Discovery

Default pattern: `test/**/*_spec.spl`

### Commands

```bash
simple test                        # All tests
simple test path/to/spec.spl      # Specific file
simple test --fail-fast            # Stop on first failure
simple test --seed 12345           # Deterministic order
simple test --format json          # JSON output
simple test --format doc           # Documentation format
simple test --list                 # List tests
simple test --only-slow            # Slow tests only
simple test --screenshots          # Capture GUI screenshots
simple test --refresh-screenshots  # Force recapture
simple test --screenshot-output doc/06_spec/image/custom
```

### Per-spec timeout budget

Three sources, most-specific-wins, resolved by
`src/app/test_runner_new/timeout_budget.spl`:

| rung | how | note |
|---|---|---|
| explicit flag | `--timeout N` / `--timeout=N` | wins over everything |
| environment | `SIMPLE_TIMEOUT_SECONDS=N` | used when no usable flag was given |
| built-in default | — | 900 s (`CLIENT_DEFAULT_TIMEOUT_SECS`) |

`0` at either the flag or the environment rung means **unlimited** (resolved to
a 365-day finite budget, which is above every downstream cap so the spec runs
directly with no daemon ceiling). A malformed value (`abc`, `-5`, `800s`) is
ignored and the next rung is consulted — never turned into a 0-second budget
that would report every spec as a timeout.

An over-budget spec FAILS **once**, with a `SPEC FILE VERDICT: ... timeout=1`
line counted as a failure in the `Results:` summary. It is never relaunched:
the light daemon claims a request (renames `<id>.req` to `<id>.req.inflight`)
BEFORE executing it, so a run killed at its budget cannot be re-served by the
next poll or by a successor daemon.
Bug: `doc/08_tracking/bug/web_showcase_slow_specs_relaunch_loop_at_900s_cap_2026-09-13.md`

### Exit Codes

| Code | Meaning |
|------|---------|
| 0 | All pass |
| 1 | Test failures |
| 2 | Environment failure |
| 3 | Invalid config |

### Runner Operational Caveats (2026-07-18)

Six critical operational facts for reliable test execution:

1. **Stale/corrupt manifest** (F1): `Test discovery found 0 test files ... but N exist on disk` + `Warning: Could not load test database` → remedy is `--refresh-manifest`. The runner correctly fail-closes this as a failed result. See `doc/08_tracking/bug/test_runner_fresh_seed_silent_noop_2026-07-17.md`.

2. **Test-DB lock contention** (F2): Refreshing the manifest while another `simple test` runs corrupts/locks the shared test database. Section runs (`simple test path/to/dir`) must be **SEQUENTIAL**, never parallel. Cross-file parallel runs risk database corruption; use a serial test wrapper or run single specs.

3. **Verification discipline** (F3): Only the final `Results: N total, ...` line is authoritative. Compile diagnostics may quote runner source containing "passed"/"failed" tokens — grepping those greenwashes a failed run. Always consume the bottom-line result summary, not intermediate diagnostic output.

4. **Test-lane exit codes** (F5, 2026-08-09): these have been repeatedly
   misattributed — `144` was chased as a spec defect for hours when no spec can
   produce it. Read the code together with the `SPEC FILE VERDICT:` line; the
   runner now prints a one-sentence gloss next to the number
   (`light_protocol.exit_code_reason`).

   | code | meaning |
   |------|---------|
   | `0` **with a verdict line** | ran, clean |
   | `0` **with NO verdict line** | **ran nothing** — never read this as a pass |
   | `1` | ordinary failure (or a client-side error such as a daemon timeout) |
   | `124` | coreutils `timeout` wall-clock kill |
   | `143` | 128+15 SIGTERM — usually the kill_monitor watchdog, which SIGTERMs any run ≥60 s at high CPU. Bootstrap / full-suite / cold-lint cannot finish without `SIMPLE_TIMEOUT_SECONDS=3600` |
   | `144` | comes from the **reporting harness, not from any spec** — not reproducible from a spec, and a `pkill -f` that matches its own wrapper produces it. Never `pkill -f`; kill by PID |
   | `255` | worker killed / light-daemon request timed out |
   | `-1` (internal) | `process_run_bounded` killed the child at its budget |

   **Timeout now always emits a verdict.** A spec killed at its per-file budget
   used to print `Process timed out`, exit 255, and *no verdict line at all*, so
   a sweep counting `^SPEC FILE VERDICT:` read the spec as **not yet run**
   instead of **broken** — the single most dangerous shape in this corpus. Every
   timeout path (inner single-runner, daemon worker, client outer bound, client
   no-response wait) now emits:

   ```
   SPEC FILE VERDICT: <path> declared>=1 executed=1 passed=0 failed=1 dropped=0 timeout=1 reason=<why> budget_ms=<N>
   ```

   Field prefix is byte-compatible with the driver's real verdict line, so
   existing parsers count it as a failure with no change; grep `timeout=1` to
   separate a killed spec from an honestly-failing one, and `reason=` for which
   layer killed it. A synthetic verdict is suppressed whenever the child already
   emitted a real one.

5. **Stale daemon lock fakes a total-RED baseline** (F6, 2026-08-09): if
   `.build/test_daemon_light/daemon.lock` records a PID that has been **reused**
   by an unrelated process, `kill -0` succeeds, the client believes a daemon is
   alive, never respawns one, and *every* spec waits out its full budget and
   exits 1 with `ERROR: test daemon timed out`. Liveness now additionally
   requires `/proc/<pid>/cmdline` to name `light_daemon`; a stale lock is
   announced by name and self-healed (lock file removed, daemon respawned). A
   D-state daemon still matches its cmdline and is deliberately left alone — it
   may be progressing. No process is ever signalled. Manual remedy if it
   recurs: `rm -rf .build/test_daemon_light`.

6. **Single-file vs directory paths** (F4): Single-file targets (`simple test path/to/spec.spl`) run via the Rust-embedded runner (fail-closed, verified); directory targets (`simple test path/to/dir`) enter `src/app/test_runner_new` (daemon route, known hang under fresh seed). For automated test workflows, prefer single-spec targets or use the self-hosted binary (`bin/release/<triple>/simple`) after bootstrap.

---

## UI System Testing

Shared UI contract testing across the **web backend** and **TUI-web proxy** surfaces. Both backends implement the same HTTP-based test API protocol (Protocol Version 1), allowing a single test suite to verify identical semantic behavior on both surfaces.

**Contract reference:** [`doc/04_architecture/ui/shared_ui_contract.md`](../../04_architecture/ui/shared_ui_contract.md)

**Supported shared surfaces:** web backend (`ui.web`), TUI-web proxy (`ui.tui_web`).
**Not part of shared claim:** native TUI, Electron, Tauri, headless (different transport/protocol).

For screenshot-backed UI verification, the test runner writes captures to `doc/06_spec/image` by default. Specs can reference those paths through `**Screenshots:**` or `**TUI Captures:**` metadata so generated markdown embeds the captured evidence.

### Architecture

Both the **web backend** (`ui.web`) and the **TUI web proxy** (`ui.tui_web`) expose a shared Test API over HTTP on localhost. Both use the same `handle_test_request` handler from `app.ui.test_api`, ensuring protocol-level parity. The TUI web proxy renders the TUI Screen buffer as terminal-emulator-style HTML (`<pre>` with ANSI colors mapped to CSS spans).

```
System Test (SPipe)
  └─ UITestClient.connect(port)
       └─ HTTP requests ─→ Web Backend (port 8080)
                         ─→ TUI Web Proxy (port 8081)
```

### Starting UI Servers

```bash
# Web backend (test API off by default; --test-api turns it on and it then needs the session token)
bin/simple ui web app.ui.sdn --port 9001 --test-api

# TUI over web (headless-friendly terminal emulator view)
bin/simple ui tui_web app.ui.sdn --port 9000
```

### UITestClient

```text
use std.ui_test.client.{UITestClient}
use std.ui_test.types.{ElementInfo, UIStateInfo}

val client = UITestClient.connect("127.0.0.1", 9001)?
client.wait_ready(5000)?

# Actions
client.click("btn_ok")?                          # Click widget
client.type_text("search_input", "query")?       # Type into input
client.submit("form_dialog")?                    # Submit form/dialog
client.drag("item_1", "target")?                  # Drag between widgets
client.send_key("enter")?                         # Send key event
client.focus_next()?                              # Move focus forward
client.focus_prev()?                              # Move focus backward

# Queries
val elem = client.get_element("btn_ok")?          # Widget state + props
val all = client.get_elements()?                   # All widgets
val state = client.get_state()?                    # UI mode, focus, title, element_count
val html = client.screenshot_html()?               # Full HTML snapshot

# Assertions (convenience)
client.check_text("status", "Saved")?             # Check text content
client.check_visible("sidebar")?                   # Check visibility
client.check_focused("search_input")?              # Check focus
client.check_enabled("btn_ok")?                   # Check enabled state
client.check_selected("checkbox_1")?              # Check selection state
client.check_exists("nav_tabs")?                   # Check existence

# Waiting
client.wait_for("modal_dialog", 3000)?             # Wait for element
```

### Test API Endpoints

| Method | Path | Body | Description |
|--------|------|------|-------------|
| POST | `/api/test/click` | `{"id":"X"}` | Inject focus + enter events |
| POST | `/api/test/type` | `{"id":"X","text":"hello"}` | Inject focus + keypress events |
| POST | `/api/test/submit` | `{"id":"X"}` | Submit form/dialog |
| POST | `/api/test/drag` | `{"from_id":"X","to_id":"Y"}` | Synthetic drag events |
| POST | `/api/test/event` | `{"event_type":"key","key":"q"}` | Raw UIEvent injection |
| GET | `/api/test/screenshot` | — | Full HTML render snapshot |
| GET | `/api/test/element?id=X` | — | Element state JSON (id, kind, visible, focused, enabled, selected, text, props) |
| GET | `/api/test/elements` | — | All widgets JSON array |
| GET | `/api/test/state` | — | App state JSON (mode, focused_id, title, theme, element_count, protocol_version) |
| GET | `/api/test/ready` | — | `{"ready":true,"protocol_version":1}` |

**Error model:** All errors return `{"error":"<code>","message":"<text>"}`. Codes: `not_found`, `element_not_found`, `method_not_allowed`, `missing_field`, `unknown_event_type`.

**Protocol version:** All responses include `X-UI-Protocol-Version: 1` header.

### Writing UI System Tests

```text
# test/03_system/gui/ui/my_app_spec.spl
# tag: slow, system

use std.ui_test.client.{UITestClient}
use app.io.mod.{process_spawn_async, process_kill, thread_sleep}

describe "My App UI":
    it "clicks button and updates status":
        val pid = process_spawn_async("bin/simple",
            ["ui", "web", "test/fixtures/ui/test_app.ui.sdn", "--port", "19042"])
        thread_sleep(1000)

        val client = UITestClient.connect("127.0.0.1", 19042)
        match client:
            Ok(c):
                c.wait_ready(5000)
                c.click("action_btn")
                val focused = c.check_focused("action_btn")
                expect(focused.is_ok()).to_equal(true)
                process_kill(pid)
            Err(e):
                process_kill(pid)
                expect(e).to_equal("")
```

### Test Helpers

Shared helpers in `test/03_system/gui/ui/helpers/ui_test_helpers.spl`:

```text
# Start/stop server with cleanup
val pid = start_ui_server("web", "app.ui.sdn", free_port())
# ... run tests ...
stop_ui_server(pid)
```

### Key Files

| File | Purpose |
|------|---------|
| `doc/04_architecture/ui/shared_ui_contract.md` | Shared UI contract (source of truth) |
| `src/app/ui.test_api/handler.spl` | Shared test API request handler |
| `src/app/ui.test_api/json.spl` | JSON serialization for widget state |
| `src/app/ui.web/async_server.spl` | Web backend server |
| `src/app/ui.tui_web/server.spl` | TUI web proxy backend (ANSI→HTML) |
| `src/lib/nogc_sync_mut/ui_test/client.spl` | UITestClient library |
| `src/lib/nogc_sync_mut/ui_test/types.spl` | ElementInfo, UIStateInfo types |
| `src/lib/nogc_sync_mut/ui_test/parse.spl` | JSON response parsing |
| `test/03_system/gui/ui/helpers/ui_test_helpers.spl` | Server start/stop helpers |
| `test/03_system/gui/ui/shared_ui_contract_spec.spl` | Cross-surface contract test suite |

### Contract Test Suite

The authoritative cross-surface proof suite is `test/03_system/gui/ui/shared_ui_contract_spec.spl`. It starts BOTH web and tui_web backends against the same fixture and verifies identical behavior across 7 categories:

1. **Protocol** — ready endpoint, protocol version, structured errors
2. **Tree/Read** — elements, element IDs, kind consistency, screenshots
3. **Actions** — click, type, submit, drag, send_key
4. **Focus/State** — focus_next, focus_prev, visibility, enabled
5. **State Endpoint** — element_count, protocol_version
6. **Errors** — element_not_found, missing_field, unknown_event_type
7. **Consistency** — read-after-write after click

Run with:
```bash
bin/simple test test/03_system/gui/ui/shared_ui_contract_spec.spl --tag slow
```

### Security

- `simple ui web` and the TUI web proxy listen on 127.0.0.1; `simple ui web --host <address>` chooses another address. Their test API refuses a request whose Host is not a loopback name, and any request that carries an Origin header.
- The test API is for local and CI testing only. On ui.web the test API is off unless --test-api is given, and then needs the session bearer (SIMPLE_UI_TOKEN for simple ui and UITestClient).
- With --host the ui.web test API also answers the configured address, still only with the bearer.

---


### Pixel-compare resolution rule (owner, 2026-11-15)

- **Never lower resolution to meet a perf budget or to make a compare pass.**
  Low resolution itself is the problem, on BOTH sides: the Simple render AND
  the reference capture (Chrome, Skia). A low-res reference is as invalid as a
  low-res Simple render. Downscaling, a smaller viewport, a lower DPI, blur or
  widened tolerance that
  hides a real difference is a defect, not a fix. Fix the renderer or the perf.
- **Text compares:** a rasterized vector (outline) font must be rendered at
  **300 DPI or more** (CSS device scale >= 3.125, i.e. 16px text >= 50 device px)
  so glyph shape, not hinting noise, is compared. Otherwise use a
  **pixel-based (bitmap) font** at its native size, where every pixel is exact
  and tolerance can be 0.
- A text compare must assert a pass bar (differing pixels / max channel delta).
  A diagnostic that only checks "it ran" is not a compare.
- Inspect pairs with `SIMPLE_COMPARE_VIEW=stay|auto` (A / B / DIFF panes).

Current gap (checked 2026-11-15):
`test/03_system/gui/pixel_compare/chromium_vs_simple_text_spec.spl` renders a
vector font (Liberation Mono 16px, smoothing off) at 1x / 96 DPI into 320x240
and only asserts `diff >= 0` — it violates both rules. Its Chrome capture
`build/pixel_compare/electron_simple_text.json` is also absent on Windows, so it
cannot run here. Fix: capture at device scale >= 3.125 (or switch the fixture
to a bitmap font) and assert a real threshold.
## Markdown Doctests on Path Runs

`config/sdoctest.sdn` controls whether a path-scoped `bin/simple test <path>`
also executes the configured markdown corpus (`sources:`):

```
sdoctest:
  path_runs: include   # include | exclude (default exclude)
```

- `exclude` (default): only markdown under `<path>` is discovered.
- `include`: files under `<path>` plus every configured source, deduplicated.
- An explicit `--sdoctest` run or a `.md` target always stays narrow.
- `SIMPLE_SDOCTEST_SPL=1 bin/simple test <file.spl>` runs the comment doctests of
  that one source file, like `--spl-doctest`. A file without a doctest fence still
  runs as a spec.
- Per-file `ignore:` paths/tags in the same config still apply.

## Best Practices

### Do

- One assertion concept per test
- Use descriptive test names: `it "returns error when user not found"`
- Use `context` for related test groups
- Use `given_lazy` for test data
- Tag appropriately (`@slow`, `@integration`)
- Clean up with `after_each` or `with_cleanup`
- Provide meaningful error messages in assertions
- Use helpers: `testing.assert_some(result, "message")` instead of manual unwrapping

### Don't

- Multiple unrelated behaviors per test
- Test implementation details
- Share mutable state between tests
- Use vague test names like `it "works"`
- Skip tests without marking `pending`
- Over-verify mocks -- verify behavior, not call counts

### Interpreter Mode Limitation

The interpreter mode test runner only verifies file loading. The `it` block bodies do not execute in interpreter mode. Use compiled mode for actual execution of test logic.

---

## Troubleshooting

### Fixture not available

```text
# Wrong -- fixture not defined:
it "uses user":
    expect(user.name).to_equal("Alice")

# Right -- define fixture first:
given_lazy :user, \:
    { name: "Alice" }
it "uses user":
    expect(user.name).to_equal("Alice")
```

### State leaking between tests

Use `given:` blocks to reset state before each test instead of `let` at context level.

### Mock not recording calls

1. Ensure you call `mock.record_call()` in your code
2. Check mock reference (same instance)
3. Print `mock.summary()` to inspect call history

### Wrong mock arguments

Arguments are stored as strings. Ensure consistency:

```text
mock.record_call(["123", "Alice"])       # Use strings
mock.was_called_with(["123", "Alice"])   # Match strings
```

### Tests are slow

1. Reduce dataset sizes (10x reduction yields ~10x speedup)
2. Mock expensive operations (I/O, network)
3. Tag slow tests with `slow_it` and run separately
4. Split large test files into logical categories

### Benchmarks show high variance

1. Increase sample size and warmup iterations
2. Run on idle machine
3. Use median instead of mean for skewed distributions

### Preprocess fault boundary (`SIMPLE_TEST_PREPROCESS_BOUNDARY`)

The runner lexes a spec's source in its own process before spawning the spec
child. A hard fault there (stack overflow, segfault) would kill the whole
sweep, so a spec that could defeat the lexer is lexed first in an isolated
child (`src/app/test_runner_new/preprocess_probe.spl`) and a crash is reported
as one FAIL for that file while the sweep continues.

The child is only started when a cheap string scan says it is needed: file
larger than 1,000,000 bytes, or more than 2,000 consecutive blank lines (the
lexer recurses once per newline inside an open bracket). Ordinary specs pay
nothing. It applies to every lane (interpreter, SMF, native, mcdc fallback,
safe mode). `source_has_bdd_structure` on the `--spl-doctest` path is a
read-only text scan and is not covered.

| value | behaviour |
|---|---|
| unset | heuristic (default) |
| `0` | boundary off (escape hatch; a hostile spec can kill the sweep) |
| `always` | probe every spec (measurement / paranoia) |

The probe script is located from the spec path (`.../test/...` prefix), then
`SIMPLE_REPO_ROOT`, then the cwd. If a spec needs isolation and the probe
cannot be found, the file FAILs closed with a message naming
`SIMPLE_REPO_ROOT`; it is never silently skipped.

## Troubleshooting: runner-level failures (the specs are fine)

### Every spec fails `unresolved name: describe` / parser error on `describe "...":`

Almost never a std.spec regression. Check, in order:

1. **Stale `.smf` stubs shadowing real modules.** `find src test -name '*.smf' | wc -l`
   — untracked `.smf` files in the source tree make `std.spec` (and other
   `std.*`) resolve to empty stubs. Quarantine them (move out); they are
   build artifacts, never git-tracked. See
   `doc/08_tracking/bug/smf_stub_shadowing_unresolved_describe_2026-07-24.md`.
2. **Missing `simple_seed` sibling.** A deployed `simple` binary is a
   compile-only frontend that delegates SSpec to a `simple_seed` in the same
   directory (`simple: seed sibling not found, skipping delegation` on
   stderr is the tell). Restore the sibling, or copy a known-good
   `{simple, simple_seed}` pair from a clean worktree's
   `build/bootstrap/full/<triple>/` to a scratch dir and run from repo root.
   Which invocation path helps depends on how old the binary is:
   - Built **before** the 2026-07-24 fix: exe path comes from argv[0], so
     **invoke the real path** (`bin/release/<triple>/simple test ...`), not the
     `bin/simple` symlink — under the symlink the sibling path comes out empty
     and delegation is skipped.
   - Built **between 2026-07-24 and `0531ca8ce266`**: identity was read by
     shelling out to `readlink -f /proc/self/exe`, which resolves the *helper*
     (`/usr/bin/readlink`). Its sibling `/usr/bin/simple_seed` never exists, so
     the CLI delegates to `bin/simple` = itself and **loops forever** — a hang
     with no output, not a test failure. No invocation path avoids this;
     drive `bin/release/<triple>/simple_seed` directly instead.
   - Built **at or after `0531ca8ce266`**: identity is canonicalized in-process
     (`rt_path_absolute("/proc/self/exe")`); either path works.

   See `doc/08_tracking/bug/cli_symlink_argv0_seed_sibling_lookup_2026-07-24.md`.
3. **Spec file outside the repo tree.** Module root is the spec file's
   directory; a spec under `/tmp` fails `module path segment 'std' not
   found`. Keep probes inside the repo (e.g. `build/`).

### `simple test` FAILs a file with "no parseable pass/fail summary" but examples look fine

Known seed-JIT false-fail for specs with 10–99 examples. `simple run
<spec>` is authoritative — if it prints `N examples, 0 failures`, the spec
is green. Verify per-file with `run` before debugging the spec.

## Post-bootstrap Stage 4 SSpec

The exact candidate runs `test/03_system/check/post_bootstrap_stage4_acceptance_spec.spl`
with absolute `STAGE4_POST_BOOTSTRAP_BINARY` and adjacent
`STAGE4_POST_BOOTSTRAP_PROVENANCE`. Use interpreter, no daemon/database/cache,
`--assert-ran`, and `--fail-fast`. Retained smoke is hash-verified, not rerun.


---

## TestDB Read-Only Query: `test query` / `test explain`

Purpose: look at recorded attempt rows for exactly one case without touching
the test database (no cold-start create, no save, no migration).

```bash
bin/simple test query   <path>::<case> [--run <id>] [--limit N] [--cursor C] [--format table|sdn]
bin/simple test query   --bug <id> | --requirement <id> [--levels unit,system] [--run <id>] [--limit N] [--cursor C]
bin/simple test explain <path>::<case> | --bug <id> | --requirement <id> [--levels ...] [--run <id>]
# direct form: bin/simple run src/app/test_runner_new/main.spl query ...
```

`--cursor` takes only the opaque token printed as `next cursor: <token>` of a
previous page. The token is bound to the case, `--run`, `--limit` and the result
rows it was issued over; a plain integer, an edited token, a token from another
query, or one issued before a new attempt was recorded is rejected with exit 2
(`invalid query`). Restart without `--cursor` to re-page.

Scoped queries (TESTDB-010): `--bug <id>` resolves the bug's `reproducible_by` spec path in
`doc/08_tracking/bug/bug_db.sdn` (an unknown bug, or one with no reproducer path, is a usage
error, not an empty result); `--requirement <id>` resolves the spec files whose `# @req` header
claims it, among the spec paths the TestDB has planned cases for. Every recorded case under the
resolved paths is returned, attempts kept separate. `--levels unit,integration,system,smoke,perf,security,other`
narrows by the `test/NN_<level>/` tree of the path (`--levels` needs `--bug` or `--requirement`;
scope flags exclude a `<path>::<case>`). Each row carries `case` and `level`; the cursor is bound
to the scope, levels and run. A requirement no recorded spec claims is exit 1 (no rows).
Per-attempt facts (plan 3.5), appended after `provenance` in table, sdn and MCP output and
shown by `explain`: `started_at_micros`, `duration_micros` (finished minus started event time),
`host` (`<arch>-<os>`), `backend` (runtime mode of the test process) and `failure` (the failed
attempt's error summary, clipped to 240 bytes). The runner records them on each trace case event
(`SIMPLE_TRACE_CASE_EVENTS=1`) and the TestDB keeps them in the sidecar table
`trace_case_event_facts`; `-` marks a fact that was not recorded (events written before this, or a
clock that failed), never zero. **Open gap:** `simple test` currently exits 2 when `SIMPLE_TRACE_CASE_EVENTS=1` (`src/app/test_runner_new/test_runner_main.spl:1578-1583`, frozen source bytes and effective options are not yet bound to preparation), so facts are today recorded only through the buildrunner path (`remote_test_runner_v1.spl`) or direct `record_trace_case_events` calls, not by a local `simple test`. Unblock: bind the frozen source bytes and worker options to the preparation receipt and lift that gate. Three more cells follow `failure`: `failure_code` (`assertion`, `panic`, `timeout`, `unknown`; classified at the emission site from the failure message, `unknown` when no signal), `definition_digest` (sha256 of the spec file bytes) and `binary_digest` (sha256 of the recording process's executable (the recorder child resolved via `self_exe_path`, never argv[0], which is the `.spl` script under the interpreter; absent when no real executable resolves)). The digests are stamped by the parent runner when it records events (`src/lib/nogc_sync_mut/test_runner/trace_digests.spl`): once per spec path and once per process, never per event. The new cells ride the same `simple.trace.case-event/v1` schema string (no version bump), and decoders reject unknown fields, so a mixed-version parent/child pair gets `Err` on the first event carrying them. Still not recorded, so not returned: artifact refs (the runner has no per-case artifact path; see `doc/08_tracking/bug/trace_plan_2026_11_14_remaining_gaps_2026-11-16.md` section 4).

Defaults: table format, `--limit 50` (explain 1000). The database path is fixed
at `doc/08_tracking/test/test_db.sdn`.

Exit codes: 0 rows found, 1 no rows, 2 usage error, unknown run, or missing /
corrupt / unsealed database.

Verified output (seed `bin/simple.exe`, release tip `75d3cba7d16`; both the
`test query` and direct forms behave the same):

```text
$ bin/simple test query test/01_unit/app/traceability/trace_matrix_spec.spl::x
no rows: no recorded attempts for test/01_unit/app/traceability/trace_matrix_spec.spl::x
(exit 1)

$ bin/simple test query nocolon
usage: simple test query (<path>::<case> | --bug <id> | --requirement <id> [--levels unit,integration,...]) [--run <id>] [--limit N] [--cursor C] [--format table|sdn]
       simple test explain <path>::<case> [--run <id>]
exit codes: 0 rows found, 1 no rows, 2 usage error or unreadable/corrupt test database
(exit 2)
```

The committed `test_db.sdn` holds no trace-case event tables, so a rows-found
example could not be produced from the repo DB. When rows exist, the source
(`src/app/test_runner_new/test_query_cli.spl`) renders one
`attempt <n> of <case> in run <id>: status=<s>` line per attempt, then
`partial: truncated, more rows exist` and `next cursor: <token>` when paged, or
`partial: some attempts are unfinished or have missing identity`. `explain`
adds a reason per status (skipped, cached, blocked and unknown never qualify as
a pass) and an `identity missing:` line. Rows are unverified framework
observations, not admitted evidence. MCP twin: `simple_test_query`.

<!-- wave-f-perf-analysis-collection-refactoring-2026-11-19 -->

## Performance Analysis and Collection Refactoring SSpec Methodology (2026-11-18)

Canonical plan: [Simple Performance Analysis and Collection Refactoring](../../03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md) (§14, §15, §16.2).

Reference system and overhead specs:
- Executable system spec: `test/03_system/app/compiler/feature/perf_analysis_collection_refactoring_spec.spl`
- Scenario manual: `doc/06_spec/03_system/app/compiler/feature/perf_analysis_collection_refactoring_spec.md`
- Analyzer overhead & feature-off guard: `test/05_perf/compiler/perf_analyzer_overhead_guard_spec.spl`

### Required Fixture Matrix per `PERF-*` Rule (§15.1–§15.4)

Every symbolic complexity, resource-contract, or collection-refactoring rule requires modern SSpec coverage (`use std.spec.*`, triple-quoted `"""` docstrings, built-in matchers only, zero `pass_todo` or tautological assertions) spanning:

1. **Positive and negative recognition fixtures (`C01..C16`, `S01`, `S13`):** Verify that sequential scans add (`O(n)`), fixed small bounds (`<= 16`) stay `O(n)`, independent traversals retain `n*m` (`PERF-COST-001`), grouped traversals retain `AggregateSize(group_count, total_elements)`, loose quadratic upper bounds yield `Unproved` rather than `Refuted` for linear contracts (`C15`), and user-defined `append`/`sum` lookalikes are never matched by method spelling alone (`S13`).
2. **13-point legality precondition fixtures (`S01..S18`):** Pair each `VerifiedSafe` local refactor (`Map`, `Filter`, `FilterMap`, `OrderedFold`, `Any`/`All`, `Find`) with negative fixtures that must downgrade to `PERF-FIX-001` (`Unavailable`) or `ReviewRequired` when input/output alias (`S03`), callbacks observe partial prefixes (`S04`) or fail mid-loop (`S05`), external references observe builder identity (`S06`), or I/O/MMIO/lock/async effects are present (`S11`).
3. **Behavioral trace comparison tests:** Compare before-and-after execution traces across:
   - final output values and visible state mutations;
   - exact callback invocation order and count;
   - short-circuit iterator consumption (`any`, `all`, `find` stopping immediately on match, `S12`);
   - empty-input behavior with non-identity `fold` seeds (`S07`);
   - non-associative recurrence order (e.g., left-to-right subtraction `fold` vs invalid reassociation, `S08`, and cancellation-sensitive floating-point order, `S09`);
   - mid-loop error propagation and scope cleanup (`S05`, `S18`).
   Tests validate the rule implementation; passing tests alone never promote an unproved patch to `VerifiedSafe` (`D10`).
4. **Cardinality, duplicate-key, and memory-growth validation (`C10`, `C12`, `S16`, `S17`):** Algorithmic redesign fixtures (`PERF-ALG-001`, `PERF-ALLOC-001`) must test duplicate-heavy and collision-sensitive keys (where all-pairs matches yield `k = n*m`), verify `group_join` per-key collection shape vs flat `join`, and track auxiliary memory growth separately from unique-key happy paths.
5. **Revision, cache, and analyzer overhead guards (`I01..I12`):** Exercise stale `EditTransaction` rejection (`StaleVersion`, `StaleHash`, `OverlappingEdits`), callee/plugin `implementation_digest` invalidation, CLI/LSP/MCP agreement on the same snapshot, single-pass linear `nodes_scanned` scaling on nested HIR without subtree re-walking (`I11`), and `T0` feature-off zero-side-table isolation (`D11`, `D12`, `I10`).

### Parallel results before QEMU and bounded admission

The parallel parent prints normal-file results and atomically persists raw SDN
receipts at `tmp/.simple-test-parallel-normal-receipts.sdn` before QEMU admission.
The receipt file uses the durable fsync-and-rename owner. The final authoritative
`SPEC FILE VERDICT` emission and summary retain their existing single owner.
The resume checkpoint carries prior progress and completed files with actual
passed or failed case outcomes; admission failures, transport errors, timeouts,
crashes, pending, blocked, unsupported, and in-development files remain eligible
for a later attempt. A failed assertion can be carried as failed progress.

Positive `process_run_bounded` deadlines include waiting for a process slot and
deduct that elapsed time from child execution. An expired admission returns
`NOT_RUN: process admission deadline expired; no child launched`; it does not
reset counters or release another owner's slot. Windows tagged child tokens must
be registered until verified completion, then untracked exactly once. Never use
a fresh helper process's counter to reset a live parent's private reservations.

The parallel pool also prints a unique `tmp/.simple-test-collected/<pid>-<time>`
invocation directory before launching children. Its durable `invocation.sdn`
records selected runtime, request options, external request reference and indexed
inventory once. Set `SIMPLE_TEST_RECEIPT_REQUEST` to the externally pinned request
artifact when collecting a campaign. Each collected child writes `<index>.sdn`
with its actual counts, class, timeout state and available owned completion
proof before verified capture cleanup. These independent files survive a global
campaign deadline; writing each child does not rewrite earlier receipts.

An absent completion proof is recorded unavailable. Receipt failure preserves
captures and blocks further admission; quarantine preserves its existing lease.
Per-child journals carry failures and timeouts as observed, and do not themselves
authorize automatic resume or turn unlaunched work into checkpoint progress.

Non-OK child results retain bounded raw stdout/stderr and available BDD bytes
as durable copies inside the invocation directory. Indexed receipts record
archive paths relative to that directory, original capture paths, availability,
and retention policy; missing evidence is unavailable. Copies commit before the
indexed receipt. Originals remain retained too. Verified OK results alone may
clean disposable captures after their receipt commits. Full omission records
retain reasons, prerequisites, owners, tracking, artifacts and resume commands.
