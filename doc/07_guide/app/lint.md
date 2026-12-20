# Lint Guide

The Simple compiler includes a multi-layer lint system for detecting code quality issues, performance anti-patterns, and stub/dummy implementations.

---

## Quick Start

```bash
# Run linter on a file
bin/simple lint file.spl

# Run lint via build system
bin/simple build lint

# Run all quality checks (includes lint)
bin/simple build check

# Guard against new LLM-style numbered duplicate artifacts
sh scripts/audit/numbered-artifact-guard.shs --working
sh scripts/audit/numbered-artifact-guard.shs --staged
sh scripts/audit/numbered-artifact-guard.shs --changed-from origin/main

# Check repo script/bin layout policy
sh scripts/check_script_layout.shs
```

Related guide:

- [script_layout_policy.md](script_layout_policy.md) — naming and placement rules for `scripts/` and `bin/`

`bin/simple build check` also runs the repository hygiene gate, which includes
`scripts/audit/numbered-artifact-guard.shs --staged`. This blocks newly added or
renamed files such as `foo_1.spl`, `foo_2.spl`, `foo_part1.md`, `foo_v2.md`,
and `foo_ver1.md`; update the existing file or choose a meaningful module name
instead. Existing source implementation shards and imported report files are
not treated as duplicate artifacts.

---

## Lint Layers

The lint system operates at three layers:

### 1. AST-Based Semantic Lints (`src/compiler/35.semantics/lint/`)

Deep analysis using the arena-based AST. Runs during compilation.

| Code | Category | Severity | Description |
|------|----------|----------|-------------|
| COLL001 | Collection | CRITICAL | Array concat in loop `arr = arr + [x]` — use `.push()` |
| COLL002 | Collection | HIGH | `.contains()` on array in loop — use Dict/Set |
| COLL003 | Collection | HIGH | `.remove(0)` queue drain in loop |
| COLL004 | Collection | MEDIUM | Loop-invariant method call — hoist before loop |
| COLL005 | Collection | MEDIUM | Chained `.filter().filter()` — combine predicates |
| COLL006 | Collection | CRITICAL | String concat in loop — use StringBuilder |
| COLL007 | Collection | HIGH | Array rebuild to pop last — use `.pop()` |
| COLL008 | Collection | MEDIUM | Unbounded global `.push()` with no reset |
| DTYP001 | Type Safety | WARNING | Positional args sharing type — use named args |
| STUB001 | Stub Impl | ERROR | Function with params returns trivial value, params unused |
| STUB002 | Stub Impl | INFO | Zero-param function returns default value (possible stub) |
| STUB003 | Stub Impl | ERROR | Whole-function explicit placeholder body (`pass_todo`, `pass_do_nothing`, `pass_dn`) in production code |
| ACC001 | Accessor Quality | ERROR | Getter/setter pair is a dummy field wrapper with no real contract or behavior |
| NAME001 | Naming Correctness | ERROR | Child method name is suspiciously similar to inherited parent API; use `@name_checked` for intentional shims |
| SPIPE001 | Test Quality | ERROR | Tautological literal assertion in spec/example |
| SPIPE002 | Test Quality | ERROR | Placeholder pass helper (`pass_todo`, `pass_do_nothing`, `pass_dn`) in spec/example |
| SPIPE003 | Test Quality | ERROR | Placeholder match-arm success/failure assertion in spec/example |
| SPIPE004 | Test Quality | ERROR | Print-based skip placeholder in spec/example |
| SPIPE005 | Test Quality | ERROR | Example has no real assertion or sanctioned skip |
| SPIPE006 | Test Quality | ERROR | Boolean-wrapper assertion such as `expect(a != b).to_equal(true)` |

### 2. Text-Scanning EasyFix Rules (`src/compiler/90.tools/fix/`)

Line-by-line text analysis with machine-applicable fixes.

| Rule ID | Confidence | Description |
|---------|------------|-------------|
| L:print_in_test_spec | Likely | Replace `print()` with `expect()` in test specs |
| L:unnamed_duplicate_typed_args | Uncertain | Add names for duplicate-typed params |
| L:resource_leak | Uncertain | Wrap resource in `with` block |
| L:spipe_missing_docstrings | Safe | Add template docstring to describe/context |
| L:spipe_manual_assertions | Likely | Replace manual `if/fail` with `expect()` |
| L:non_exhaustive_match | Safe | Add missing match arms with `todo()` |
| E:typo_suggestion | Likely | Fix misspelled identifiers |
| E:parser_contextual_keyword | Likely | Fix contextual keyword syntax |
| E:type_mismatch_coercion | Uncertain | Insert type coercion |
| L:deprecated_if_let | Likely | Replace `if let` with `if val` |
| L:struct_construction_parens | Safe | Fix struct construction syntax |
| L:stub_impl | Likely | Function with params returns trivial literal |
| L:unknown_decorator | Likely | Unknown `@decorator` not in whitelist |
| L:unknown_attribute | Likely | Unknown `#[attribute]` not in whitelist |
| L:export_outside_init | Certain | `export` statement outside `__init__.spl` |
| L:init_boundary_violation | Uncertain | Import bypasses `__init__.spl` boundary |
| L:bypass_with_code_files | Uncertain | `#[bypass]` in `__init__.spl` with sibling code |
| L:bare_bool | Uncertain | Bare `bool` parameter — suggest enum |
| L:spipe_no_print_based_tests | Certain | Print-based BDD framework in `_spec.spl` |
| L:spipe_minimal_docstrings | Likely | Test file has too few docstrings |

### 3. Semantic Linter Tool (`src/compiler/90.tools/lint/main.spl`)

Combined pattern-based + EasyFix pipeline with severity control.

| Category | Codes | Description |
|----------|-------|-------------|
| Safety (S) | S001-S003 | Memory safety, null checks, unsafe blocks |
| Correctness (C) | C001-C003 | Unreachable code, non-exhaustive match, type mismatch |
| Warning (W) | W001-W003 | Unused variables/imports, dead code |
| Style (ST) | ST001-ST003 | Naming conventions (snake_case, PascalCase, UPPER_SNAKE) |
| Concurrency (CC) | CC001-CC002 | Shared mutable state, thread safety |
| Database (D) | D001 | Direct database file writes |
| TODO (T) | T001-T004 | TODO/FIXME format compliance |
| Import (I) | I001-I003 | Unfold declarations, missing __init__.spl |
| Stub (STUB) | STUB001-STUB003 | Trivial/dummy implementations |
| SPipe quality (SPIPE) | SPIPE001-SPIPE006 | Tautology and placeholder-success checks in test/spec files |
| Arguments (ARG) | ARG001-ARG002 | Too many function parameters |
| Accessor (ACC) | ACC001 | Dummy getter/setter field-wrapper contracts |
| Name (NAME) | NAME001 | Similar inherited method names without `@name_checked` |

---

## Accessor and Inherited-Name Lints

### ACC001: Dummy Accessor Pair (ERROR)

Fires when a field is exposed only through a trivial getter/setter pair that
does not add validation, conversion, synchronization, tracing, or another real
contract. This catches LLM-generated "wrappers" that make public API shape look
intentional while preserving raw field semantics.

### NAME001: Similar Parent Method Name (ERROR)

Fires when a child class introduces a method name close enough to an inherited
parent method that it is likely a misspelling or accidental shadowing. Add
`@name_checked` to the intentional child method when the near-name is deliberate
compatibility surface.

---

## Argument Count Lint (ARG001/ARG002)

Detects functions with too many parameters, which hurts readability and is often a sign the function should be refactored.

### ARG001: Too Many Parameters (WARNING)

Fires when a function has more than 7 parameters (excluding `self`).

```text
# WARNED — 8 parameters
fn create_user(name: text, email: text, age: i64, role: text,
               dept: text, manager: text, office: text, phone: text):
    ...
```

### ARG002: Excessive Parameters (ERROR)

Fires when a function has more than 12 parameters.

### What is NOT Flagged

```text
# Constructors (need all struct fields)
fn new(name: text, email: text, age: i64, role: text,
       dept: text, manager: text, office: text, phone: text) -> User:
    ...

# FFI wrappers (_ffi_ or _raw_ prefix)
fn _ffi_create_window(x: i64, y: i64, w: i64, h: i64,
                      title: text, flags: i64, parent: i64, style: i64):
    ...

# extern fn (separate AST node, not checked)
extern fn rt_create_window(x: i64, y: i64, w: i64, h: i64,
                           title: text, flags: i64, parent: i64, style: i64)
```

### Fixing ARG Warnings

Group related parameters into a struct:

```text
# Before (warns)
fn create_user(name: text, email: text, age: i64, role: text,
               dept: text, manager: text, office: text, phone: text):
    ...

# After (clean)
struct UserInfo:
    name: text
    email: text
    age: i64
    role: text
    dept: text

fn create_user(info: UserInfo, manager: text, office: text):
    ...
```

---

## Stub Implementation Lint (STUB001-STUB003)

Detects functions with trivial/dummy implementations that may be unintentional stubs.

### STUB001: Trivial Return with Unused Parameters (ERROR)

Fires when a function has parameters but its body is a single trivial expression that doesn't reference any of them.

```text
# WARNED — params unused, returns bare 0
fn gc_malloc(size: i64) -> i64: 0

# WARNED — params unused, returns empty string
fn load_config(path: text) -> text: ""

# WARNED — params unused, returns false
fn is_supported(feature: text) -> bool: false

# WARNED — params unused, returns Ok(nil)
fn run_backend(module: text) -> Result:
    Ok(nil)
```

### STUB002: Zero-Param Default Return (INFO)

Fires when a zero-parameter function returns a type-default value. Lower confidence since it could be a legitimate constant.

```text
# INFO — returns default 0 (possible stub)
fn get_count() -> i64: 0

# NOT flagged — non-zero is a legitimate constant
fn max_retries() -> i64: 42

# NOT flagged — non-empty string is a constant
fn method_get() -> text: "GET"

# NOT flagged — true is not a default value
fn is_enabled() -> bool: true
```

### STUB003: Explicit Placeholder Function Body In Production Code (ERROR)

Fires when non-test source uses a single whole-function placeholder body such as
`pass_todo(...)`, `pass_do_nothing(...)`, or `pass_dn(...)`.

```text
fn not_done(port: i64) -> i64:
    pass_todo("implement driver read path", "tracked by SIMPLE-123")
```

```text
fn noop_handler(event: text):
    pass_do_nothing("event is intentionally ignored by this sink")
```

### Required Comment Lints (REQC001-REQC004)

Required-comment lints are warning-first migration diagnostics for dangerous
escape hatches:

```text
pass_todo("what remains", "hint or issue")
pass_do_nothing("why no-op is correct")
todo("what remains", "hint or issue")
case _("why catch-all is correct"):
```

---

## SPipe Placeholder Quality Lints (SPIPE001-SPIPE006)

These lints only apply to test/spec files and are deny-by-default. Their job is
to stop fake success signals from being counted as proof.

### SPIPE001: Tautological Literal Assertion (ERROR)

Fires on literal-success assertions such as:

```simple
expect(true).to_equal(true)
expect(false).to_equal(false)
```

Use a real assertion against returned data, state, or capability status instead.

### SPIPE002: Placeholder Pass Helper In Example (ERROR)

Fires when a spec/example body contains:

```text
pass_todo
pass_do_nothing
pass_dn
```

For environment/tooling gaps, use `skip:` or assert an explicit `skip:` /
`blocked:` capability result.

### SPIPE003: Placeholder Match-Arm Success (ERROR)

Fires on match-arm placeholders such as:

```text
case Ok(_): expect(true).to_equal(true)
case Err(_): pass_do_nothing
```

Match arms must assert concrete fields or messages, not a literal-success stand-in.

### SPIPE004: Print-Based Skip Placeholder (ERROR)

Fires on print-and-return skip placeholders such as:

```text
it "prints skip and returns":
    print "[skip] env unavailable"
    return
```

Use `skip:` for sanctioned environment skips instead of pretending the example passed.

### SPIPE005: No Real Assertion Or Sanctioned Skip (ERROR)

Fires when an `it` or `slow_it` body has no real assertion and no sanctioned `skip:`.

```text
it "just calls helper":
    run_check()
```

Examples must either assert a concrete result or use `skip:` when the environment legitimately cannot execute them.

### SPIPE006: Boolean-Wrapper Assertion (ERROR)

Fires when a spec wraps a comparison inside `expect(...)` and then compares that
boolean to `true` or `false`.

```text
expect(code != 0).to_equal(true)
expect(result_count > 1).to_be(true)
```

Assert the underlying value directly instead:

```text
expect(code).to_be_greater_than(0)
expect(result_count).to_be_greater_than(1)
```

### What is NOT Flagged

```text
# Already marked — pass_todo is explicit
fn not_yet(data: text):
    pass_todo("implement later")

# Already marked — pass_do_nothing is intentional
fn noop_handler(event: text):
    pass_do_nothing

# Self-documenting name — _noop_ prefix suppresses
fn _noop_load(path: text) -> text: ""

# Uses parameters — not a stub
fn identity(x: i64) -> i64: x

# Multi-statement body — not a single-expression stub
fn process(data: text) -> i64:
    val result = parse(data)
    result.len()
```

### Fixing Stub Warnings

For intentional stubs, add a marker:

```text
# Before (warns)
fn gc_malloc(size: i64) -> i64: 0

# After (suppressed) — intentional no-op
fn gc_malloc(size: i64) -> i64:
    pass_do_nothing("runtime uses refcounting, GC is not needed")
    0

# After (suppressed) — not yet implemented
fn gc_malloc(size: i64) -> i64:
    pass_todo("implement GC allocation", "tracked by SIMPLE-123")
    0
```

---

## Lint Configuration (`simple.sdn`)

The linter reads project-wide lint levels from `simple.sdn`:

```sdn
[lints]
primitive_api = "warn"
bare_bool = "warn"
bare_text = "warn"
bare_text_domain = "warn"
export_outside_init = "deny"
too_many_arguments = "warn"
wildcard_match = "allow"
```

### All Configurable Lints

| Name | Default | Description |
|------|---------|-------------|
| `primitive_api` | warn | Bare primitives in public APIs |
| `bare_bool` | warn | Boolean parameters (suggest enum) |
| `bare_text` | warn | Public `text` with no domain name (use a domain type or `unit X: text`); warn in every profile |
| `bare_text_domain` | warn | Public `text` whose name reads as a domain (`url`, `path`, `host`, `sql`, ...); deny in robust/critical |
| `print_in_test_spec` | warn | `print()` in test specs |
| `todo_format` | warn | TODO/FIXME format compliance |
| `spipe_no_print_based_tests` | **deny** | Print-based BDD tests |
| `spipe_missing_docstrings` | warn | Missing docstrings in describe/context |
| `spipe_minimal_docstrings` | warn | Too few docstrings in test files |
| `spipe_manual_assertions` | warn | Manual pass/fail instead of expect() |
| `spipe_placeholder_tests` | **deny** | Tautology / pass-helper placeholder assertions |
| `spipe_empty_examples` | **deny** | `it`/`slow_it` with no real assertion or skip |
| `spipe_boolean_wrapper_assertions` | **deny** | `expect(<comparison>).to_equal(true/false)` |
| `unnamed_duplicate_typed_args` | warn | Same-typed params without names |
| `resource_leak` | warn | Unclosed resources |
| `wildcard_match` | allow | Wildcard `_` in match |
| `non_exhaustive_match` | warn | Missing match arms |
| `export_outside_init` | **deny** | Exports outside `__init__.spl` |
| `init_boundary_violation` | warn | Import bypasses `__init__.spl` |
| `bypass_with_code_files` | warn | `#[bypass]` with sibling code |
| `unknown_decorator` | warn | Unknown `@decorator` |
| `unknown_attribute` | warn | Unknown `#[attribute]` |
| `too_many_arguments` | warn | Functions with >7 params |
| `stub_impl` | **deny** | Trivial or explicit placeholder implementation bodies |

### File-Level Overrides

Use attributes to override lint levels per-file:

```text
#![allow(primitive_api, bare_bool)]   # Inner attribute — file-level

#[allow(too_many_arguments)]          # Outer attribute — file-level (before first definition)
fn complex_fn(a, b, c, d, e, f, g, h):
    ...

#[allow(unknown_annotation)]          # Meta-lint: suppresses both unknown_decorator + unknown_attribute
```

---

## Auto-Fix

```bash
# Preview fixes
bin/simple fix file.spl --dry-run

# Apply safe fixes only
bin/simple fix file.spl

# Apply all fixes (including uncertain)
bin/simple fix file.spl --all

# Interactive mode
bin/simple fix file.spl --interactive
```

---

## Severity Levels

| Level | Behavior |
|-------|----------|
| Deny | Exit code 1, blocks build |
| Warn | Reported, doesn't block by default |
| Allow | Info level, not enforced by default |

Override with flags:

```bash
bin/simple lint file.spl --deny-all    # Treat all warnings as errors
bin/simple lint file.spl --warn-all    # Raise configured allow rules to warnings
bin/simple lint file.spl --json        # Emit JSON Lines diagnostics and summaries
bin/simple lint file.spl --fix-dry-run # Preview safe lint fixes without writing
```

---

## File Locations

| Component | Path |
|-----------|------|
| Collection lint | `src/compiler/35.semantics/lint/collection_patterns.spl` |
| Duplicate typed args lint | `src/compiler/35.semantics/lint/duplicate_typed_args.spl` |
| Primitive API lint | `src/compiler/35.semantics/lint/primitive_api.spl` |
| Argument count lint (AST) | `src/compiler/35.semantics/lint/argument_count.spl` |
| Argument count lint (Rust) | `src/compiler_rust/compiler/src/lint/checker.rs` |
| Stub impl lint (AST) | `src/compiler/35.semantics/lint/stub_impl.spl` |
| Stub impl lint (text) | `src/compiler/90.tools/fix/rules/impl/lint_stub.spl` |
| EasyFix registry | `src/compiler/90.tools/fix/rules/registry.spl` |
| Semantic linter + LintConfig | `src/compiler/90.tools/lint/main.spl` |
| Annotation lint (text) | `src/compiler/90.tools/fix/rules/impl/lint_annotation.spl` |
| Module boundary lint (text) | `src/compiler/90.tools/fix/rules/impl/lint_module.spl` |
| Bare bool lint (text) | `src/compiler/90.tools/fix/rules/impl/lint_bool.spl` |
| Spec lint (text) | `src/compiler/90.tools/fix/rules/impl/lint_spec.spl` |
| Diagnostics | `src/compiler/00.common/diagnostics/` |
| Error codes | `src/compiler/00.common/error_codes.spl` |

---

## CI Enforcement Lanes

Two strict CI lanes enforce warning-free builds:

### Rust Strict Lane (`.github/workflows/rust-tests.yml`)

Runs `cargo clippy --workspace --all-targets -- -D warnings` from
`src/compiler_rust/`. All Clippy warnings are errors. Prerequisites:
primitive-sort runtime NEON threshold constants must compile cleanly.

### Simple Strict Lane (`.github/workflows/simple-strict-lints.yml`)

Runs the bootstrap compiler with `--deny-all` against code-quality canary specs:

```bash
src/compiler_rust/target/bootstrap/simple lint \
  test/03_system/code_quality/allow_suppressions_spec.spl \
  test/03_system/code_quality/bare_bool_lint_spec.spl \
  test/03_system/code_quality/primitive_api_lint_spec.spl \
  test/03_system/code_quality/warning_allow_root_cause_cleanup_spec.spl \
  --deny-all
```

Uses the bootstrap runtime directly (not `bin/simple lint`) due to the
lint-wrapper segfault tracked in repo bug docs.

### Regression Canary

`test/03_system/code_quality/warning_allow_root_cause_cleanup_spec.spl` guards:
- Rust workflow targets `src/compiler_rust` (not removed legacy `rust/` tree)
- Simple strict workflow exists and uses `--deny-all`
- Primitive-sort runtime defines NEON threshold constants

### Suppressing Warnings

File-level `#![allow(rule_name)]` is the override mechanism. When removing a
suppression, verify the underlying issue is actually fixed — not just moved.
`@extern(...)` is still flagged as `unknown_attribute`; those allows remain
justified until the classifier root cause is fixed.

---

## Dynamic Capability Acquisition Lint (DCA001-DCA002)

Source: `src/compiler/35.semantics/lint/dynamic_capability_acquire.spl`.
Spec: `test/01_unit/compiler/lint/dynamic_capability_acquire_spec.spl`.

In a mission-critical build the set of capabilities a process holds is decided
once, at boot, from a pinned manifest. Acquiring a capability in the middle of a
control loop means a failed acquisition surfaces where there is no safe way to
handle it. These rules push acquisition back into the composition root.

### DCA001: Capability acquired outside `@init_phase` (severity from config)

Fires on a single-value capability-group acquisition in a function that is not
marked `@init_phase`:

```text
# WARNED — acquisition inside a control-loop function
fn render_frame(src: Host):
    val g = GpuCaps.from(src)          # the static P0's `with` sugar generates
    val d = ref_debug_profiler(src)    # per-backend interim helper (P2)

# CLEAN — acquired once at boot and passed down
@init_phase
fn boot(src: Host):
    val g = GpuCaps.from(src)
```

Recognised spellings: `G.from(...)`, `G__from(...)` (the same generated static),
and `<backend>_debug_profiler(...)`.

**Not flagged: accessor pairing.** Building a group by pairing
`session.debug()` with `session.profile()` is a *correctness* defect, not a
policy question when the halves are `struct` values (value types: two
independent copies that diverge). Under the 2026-11-06 owner decision `class`
values are reference types on every lane, and pairing two class handles no
longer diverges. That belongs to
`doc/08_tracking/bug/capability_group_from_unsound_under_value_semantics_2026-08-09.md`;
reporting it as a DCA001 warning would imply it is merely discouraged.

**Severity is configuration, not a constant.** It comes from
`critical.dynamic_acquire` in `config/critical_mode.sdn`:

| value   | effect                                | when                             |
|---------|---------------------------------------|----------------------------------|
| `allow` | no diagnostics                        | default outside critical mode    |
| `warn`  | diagnostic, build still succeeds      | critical mode's default **today**|
| `error` | build fails                           | critical mode's **target** state |

The requirement is "a warning now, promotable to an error later", so promoting
the rule is that one config line and needs no code change. An unrecognised mode
is treated as `warn`, never `allow` — a config typo must not silently disable
the lint. The shipped config has `critical.enabled: false`, so the rule
contributes nothing to a non-critical build.

### DCA002: `gpu.backend` must be manifest-pinned in critical mode (ERROR)

Under critical mode `gpu.backend` must name a concrete backend; `auto` and an
unset value are rejected because they defer the choice to a boot probe.

```
critical:
  enabled: true
  gpu:
    backend: cuda(sm80)      # OK
  # backend: auto            # DCA002
```

### DCA003: boot-time probe-vs-manifest refusal (runtime, not lint)

`std.critical.capability_manifest.verify_gpu_manifest_pin(manifest, probed,
critical)` is the boot gate. In critical mode, if the probe disagrees with the
pinned backend the process **refuses to start** with a report naming both
sides. It is a promoted fault path, not a fallback: it never downgrades to
whatever the probe found, because running unvalidated code paths is the exact
failure the pin exists to prevent.

---

<!-- antigravity-early-defect-detection-2026-11-18 -->

## Cost Tiers, Pre-Execution Admission, and Coverage Receipts

See the master architecture and rollout plan in [early_defect_detection_2026-11-18.md](../../03_plan/compiler/early_defect_detection_2026-11-18.md) (`WP-01`, `WP-02`, `WP-04`).

### Rule Cost Tiers (`Low`, `Medium`, `High`)

Every supplemental lint and fix producer in `src/compiler/90.tools/lint/_LintMain/rule_cost_tier.spl`, `src/compiler/90.tools/lint/static_rules.spl`, and `src/compiler/90.tools/fix/rules/registry.spl` declares an explicit execution cost tier (unmeasured supplemental rules default to `High`):

| Cost Tier | Scope of Work | Admitted Execution Profiles |
|-----------|---------------|-----------------------------|
| `Low` | Bounded single-pass AST/HIR/lexical checks using already-available local facts | Normal build/check, `lint --fast`, interactive LSP, default full lint |
| `Medium` | Extra module/function passes, cold header/export indexing, serialization sweeps | Default full lint (`bin/simple lint`), explicit LSP/MCP lint jobs, CI assurance |
| `High` | Interprocedural dataflow, alias/resource reasoning, whole-graph/cross-artifact audits | Default full lint (`bin/simple lint`), explicit LSP/MCP lint jobs, CI assurance |

Default full lint (`bin/simple lint` without `--fast`) enables **all applicable `Low + Medium + High` analyses** in the requested file/module/workspace scope (`ED-03`, `ED-T03`). Normal compilation runs mandatory language validity plus admitted `Low` checks only (`ED-02`, `ED-T01`), and compilation acceptance never depends on whether cached `Medium`/`High` lint findings happen to be warm (`ED-T33`).

### Pre-Execution `--fast` Cost-Tier Ceiling (`tier_profile`)

Cost admission is enforced **before** loading plugins, building transitive import closures, or invoking analysis/fix producers (`src/compiler/90.tools/lint/_LintMain/entry_and_fixes.spl`, `src/compiler/90.tools/lint/_LintMain/lint_checks.spl`, `src/compiler/90.tools/fix/rules/registry.spl`):

- Passing `--fast` sets a hard `Low`-only cost-tier ceiling (`FastLint`).
- Severity flags and directives (`--warn-all`, `--deny-all`, `simple.sdn` `[lints]`, and file-level `@warn`/`@deny` or `#![warn(...)]`/`#![deny(...)]`) govern the **severity presentation** of admitted, completed findings only (`ED-09`).
- Neither `--warn-all`, `--deny-all`, nor file-level `@warn`/`@deny` can ever override `--fast` or `NormalBuild` to dispatch `Medium` or `High` producers (`ED-T02`). Post-execution filtering of already-executed heavy checks is forbidden.

### Honest Coverage and Budget Exhaustion Receipts

CLI lint (`src/app/io/cli_lint_commands.spl`), the lint kernel (`src/lib/common/lint_kernel/model.spl`), and canonical batches (`src/lib/common/diagnostics/diagnostic_batch.spl`, `src/lib/common/diagnostics/diagnostic_batch_v1_schema.sdn`) emit real per-rule and per-file execution receipts rather than inferring coverage from static rule-catalog counts:

- Each run records `applicable`, `complete`, `pending`, `exempted`, `unsupported`, and `timed_out` counts alongside the evaluated scope (`file`, `changed_files`, or `workspace`) and `policy_digest`.
- Explicit `@allow` suppressions and profile exemptions are recorded as `exempted`, never silently counted as clean analyzed passes.
- Unsupported rules/toolchains report `unsupported` (`ED-T04`), parser-recovery runs report partial/incomplete semantic coverage (`ED-T06`), and changed-file or `--fast` runs record their restricted scope so they cannot satisfy a full-workspace assurance gate (`ED-T30`).
- When a rule or worker hits time/memory limits or crashes, `budget_exhausted` and batch status reflect `timed_out` or `incomplete` (`ED-T05`) — **never** a fabricated `pass` or cached negative ("no defects") result (`ED-07`).

---

## Related Commands

- `simple build check` — All quality checks
- `simple build fmt` — Code formatting
- `simple duplicate-check` — Code duplication detection
- `simple doc-coverage` — Documentation coverage

<!-- wave-f-perf-analysis-collection-refactoring-2026-11-19 -->

## Symbolic Performance Analysis & Safe Collection Refactoring Profiles (`PERF-*`)

Canonical plan: [Simple Performance Analysis and Collection Refactoring](../../03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md) (`D06`–`D10`, §8.3, §9.2, §10.3, §11.3, §16.2).

Lint is the canonical default owner (`D07`) of symbolic complexity composition, caller cost propagation, conservative loop-idiom recognition, and safe collection refactoring (`src/compiler/35.semantics/perf/` and `src/compiler/35.semantics/perf_facts/`). CLI, CI, LSP, and MCP project the same `PerfFindingRecordV1` and `DiagnosticBatchV1` results rather than maintaining separate analyzers.

### Perf Lint Profiles and Cost-Tier Mapping

| CLI / Profile Invocation | Analysis Tier | Scope of Work |
|--------------------------|---------------|---------------|
| `simple lint --profile perf-fast` (or `lint --fast`) | `T1` (`Low`) | Single-pass bottom-up recognition of the 6 conservative loop idioms (`Map`, `Filter`, `FilterMap`, `OrderedFold`, `Any`/`All`, `Find`) and local known-library cost composition. |
| `simple lint --profile perf [--changed] [--format json]` | `T1 + T2` (`Low + Medium`) | Compositional caller cost propagation (`FunctionCostSummaryV1`), multivariate size substitution (`O(n*m)` `PERF-COST-001`), baseline comparison (`PERF-COST-002`), resource contract checks (`PERF-CONTRACT-001/002`), and `PERF-ALG-001` / `PERF-ALLOC-001` advisories. |
| `simple lint --profile perf --explain PERF-COST-001` | Metadata / Provenance | Expands rule rationale, size definitions, `BoundEvidenceV1` assumptions, and caller-to-callee provenance chains. |
| `simple lint --profile perf --fix-safe` | Explicit Write (`P2`) | Applies only `VerifiedSafe` local refactors whose 13 semantic legality obligations, document revisions, and callee/model dependency fingerprints match; skips `ReviewRequired` algorithm changes and never inserts `@allow` suppressions. |
| `simple lint --profile perf-deep` | `T1..T3` (`High`) | Enables bounded recurrence/loop-bound solvers and deeper equivalence checks behind finite per-unit budgets (`PERF-ANALYSIS-001` on timeout). |

### Severity and Suppression Rules for `PERF-*`

- `PERF-STYLE-001` (loop-to-collection assist) remains Hint/Assist even under `--deny-all`; imperative loops are never treated as defects (`D09`).
- `PERF-FIX-001` represents a disabled refactoring candidate (`PerfFixApplicability.Unavailable`) with an explicit unmet-obligation reason, not a warning on the user's loop.
- `PERF-CONTRACT-001` (refuted contract) is an Error in the contract's enforcement profile; `PERF-CONTRACT-002` (unproved contract) warns by default and becomes an Error only in an explicit strict-verification profile, always stating `"unproved"` rather than `"violated"`.
- Intentional suppressions require file-scoped `@allow(named_rule) # reason: <description>` (`LINTALLOW001` rejects missing reasons or wildcard suppressions).


---

## Advisory Implementation Comment Review (`IMPC001`)

Implemented in `src/compiler/35.semantics/lint/implementation_comment.spl`, `src/compiler/90.tools/lint/_LintMain/entry_and_fixes.spl`, `src/lib/nogc_sync_mut/lsp/lsp_comment_extract.spl`, `src/lib/common/diagnostics/comment_finding_history_v1.spl`, and `src/app/llm_caret/finish_review_v1.spl`.

- **Scope & Exemptions**: Uses a lexer-accurate string/triple-quote/comment scanner and visibility/scope tracker. Implementation comments inside function/method bodies trigger `IMPC001` (`implementation_comment`, default advisory `warn`). Preserves attached public API docstrings (`"""..."""`), executable SDoctests, file-top licenses, `@generated` headers, tool directives, existing `REQC001`–`REQC004` required rationales (`REQC` precedence), and inline SSpec scenario comments (`describe`/`context`/`it` bodies, while adjacent helper functions follow source rules).
- **Changed-Range & Whole-Tree Modes**: Incremental LSP / CLI lint checks changed line ranges (`SIMPLE_LINT_CHANGED_RANGES`); explicit whole-tree audit runs via `SIMPLE_LINT_WHOLE_TREE_COMMENTS=1`.
- **Safe Predicate Extraction (`extract_private_predicate`)**: LSP code actions operate on unsaved `DocumentSnapshot` buffers via `EditTransaction`, withhold automatic edits on mutation, effectful calls, `await`, volatile state, shadowing, name collisions, incomplete parses, or stale document versions, and verify the re-parsed/re-checked candidate before application.
- **Finding History & Dispositions**: Stored in `simple.comment.finding-history/v1` SDN (`CommentFindingRecordV1`). Cosmetic line movement preserves unambiguous prior dispositions while semantic context changes or policy bumps reopen findings. Deleting a comment without modifying code structure records `FindingDispositionV1.ProseCleanup` with `structural_credit = false`.
