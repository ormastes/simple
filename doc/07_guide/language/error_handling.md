# Simple Language Error Handling

This guide covers error handling with `Result<T, E>`, `Option<T>`, the `?` operator, and the compiler's error recovery system.

---

## Result and Option Types

Simple uses `Result<T, E>` for operations that can fail and `Option<T>` for values that may be absent. There are no `try`/`catch`/`throw` keywords -- this is by design.

### Result

```simple:skip
enum Result<T, E>:
    Ok(T)
    Err(E)

fn divide(a: i64, b: i64) -> Result<i64, text>:
    if b == 0:
        return Err("division by zero")
    Ok(a / b)
```

### Option

Compatibility-only example: `return nil` in a safe return is `NIL-UNSAFE-001`,
and a public `Option<T>` input/field is `ROB-OPT-001`/`-002`. Robust APIs use
`Result` or a domain enum — see
[robust_semantic_absence.md](robust_semantic_absence.md).

```simple:skip
enum Option<T>:
    Some(T)

fn find_user(id: i64) -> Option<User>:
    if id == 0:
        return nil
    Some(lookup(id))
```

---

### `Some`/`None` patterns need an Option subject (`SPL-PAT-001`)

A `Some(..)` or `None` pattern is only valid when the subject's static type is
`T?` / `Option<T>`. Matching it against a plain `i64`, `text`, `bool`, `f64` or
`char` is a compile error (as Rust `E0308` and Swift reject it); it is never a
silent bind. `text.index_of` returns a plain `i64` (`-1` on a miss), not an
Option:

```text
val idx = s.index_of(":")
match idx:
    Some(i): use(i)       # error[SPL-PAT-001]: pattern `Some(_)` expects Option<T>, found i64
    nil: miss()

val idx = s.index_of(":")  # fix: test the value itself
if idx >= 0:
    use(idx)
```

If absence is genuinely possible, make the subject optional (`i64?`) and use
`if val i = x:`. The rule is `deny` in every profile
(`config/policy/diagnostic_policy.sdn`) and takes no exception.

The same holds for `if val x = e` and `while val x = e`: `e` must be optional.
On a plain value the test is always true, so the `else` branch never runs and
the `while` never ends. This is `warning[SPL-PAT-001]` now and becomes an
error.

A condition cannot be joined to the bound value. In `if val x = a and b:` the
value is the whole `a and b`, a truth value, so `x` would not be the payload of
`a`. The compiler refuses `and` / `or` there, also after `elif val` and
`while val`. Test the condition inside:

```simple
if val x = opt(i):
    if i > 0: use(x)
```

If the truth value is what you want, bind it with `val hit = a and b`.

## The ? Operator

The `?` operator propagates errors up the call stack. If the value is `Err` or `nil`, it returns early from the current function:

```simple:skip
fn load_config(path: text) -> Result<Config, text>:
    val content = file_read(path)?            # Returns Err if file_read fails
    val parsed = parse_toml(content)?         # Returns Err if parsing fails
    Ok(parsed)

fn load_and_validate() -> Result<Data, Error>:
    val config = parse_config(path)?
    val data = validate(config)?
    Ok(data)
```

A member can follow directly: `file_read(path)?.trim()` is `(file_read(path)?).trim()`
when `file_read` returns a `Result`.

The `?` operator only works inside functions that return `Result` or `Option`.

---

## Pattern Matching on Errors

Handle errors explicitly with `match`:

```simple:skip
match divide(10, 0):
    Ok(value): print "Result: {value}"
    Err(msg): print "Error: {msg}"

match find_user(42):
    Some(user): process(user)
    None: print "User not found"
```

---

## Optional Chaining

Use `?.` for safe navigation through potentially nil values, and `??` for providing defaults.
On a `Result`, `?.` is `?` followed by the member and returns the `Err`; see
[`?.` on a `Result`](../quick_reference/syntax_quick_reference.md#-on-a-result).

```simple:skip
val name = user?.profile?.name        # Option<text>
val display = name ?? "Anonymous"     # text, with fallback

if user.?:
    process(user)
```

---

## Error Design Patterns

### Custom Error Types

```simple:skip
enum ConfigError:
    FileNotFound(text)
    ParseError(text)
    ValidationError(text)

fn parse_config(path: text) -> Result<Config, ConfigError>:
    if not file_exists(path):
        return Err(ConfigError.FileNotFound(path))
    val content = file_read(path)
    match parse_toml(content):
        Ok(config): Ok(config)
        Err(msg): Err(ConfigError.ParseError(msg))
```

### Validated Construction

Return `Option` or `Result` from constructors that can fail:

```simple:skip
struct Age:
    value: i64

impl Age:
    fn new(value: i64) -> Option<Age>:
        if value >= 0 and value <= 150:
            return Some(Age(value))
        nil

struct Email:
    value: text

impl Email:
    fn new(value: text) -> Result<Email, text>:
        if not value.contains("@"):
            return Err("invalid email: {value}")
        Ok(Email(value: value))
```

### Chaining with ? and map

```simple:skip
fn process_user_email(id: i64) -> Result<text, Error>:
    val user = find_user(id)?
    val email = user.email?
    val validated = Email.new(email)?
    Ok(validated.value)
```

---

## Error Recovery (Compiler)

The Simple compiler detects common syntax mistakes from other languages and provides helpful suggestions during parsing.

### How It Works

When the parser encounters a token that looks like a mistake from another language, it emits a contextual hint with:
- The error severity (Error, Warning, Info, Hint)
- A suggested fix
- Side-by-side examples showing the wrong and correct syntax

### Common Detected Mistakes

| From | Wrong | Correct | Severity |
|------|-------|---------|----------|
| Python | `def foo():` | `fn foo():` | Error |
| Python | `None` | `nil` | Error |
| Python | `True`/`False` | `true`/`false` | Error |
| Rust | `let mut x` | `var x` | Error |
| Rust | `::<T>` | `<T>` | Hint |
| Java | `public class` | `pub struct` | Error |
| Java | `void foo()` | `fn foo():` | Error |
| Java | `new Type()` | `Type(...)` | Error |
| TypeScript | `function foo()` | `fn foo():` | Error |
| TypeScript | `const x` | `val x` | Error |
| TypeScript | `interface I` | `trait I:` | Error |
| Any | `Type[T]` | `Type<T>` | Warning |

### Example Output

```
error: Common mistake detected: Replace 'def' with 'fn'
  --> line 1:1
   |
 1 | def calculate(x):
   | ^

Suggestion: Replace 'def' with 'fn'

Help:
Use 'fn' to define functions in Simple, not 'def'.

Python:  def add(a, b):
Simple:  fn add(a, b):
```

---

<!-- antigravity-early-defect-detection-2026-11-18 -->

## Deterministic Diagnostic Policy and Batch Completeness

See [early_defect_detection_2026-11-18.md](../../03_plan/compiler/early_defect_detection_2026-11-18.md) (`WP-02`, `WP-04`, `ED-07`, `ED-09`).

### `DiagnosticRulePolicy` and Drift-Free `policy_digest`

Compiler diagnostics, lint rules, LSP, and MCP share one deterministic policy resolver in `src/compiler/00.common/diagnostics/diagnostic_rule_policy.spl` backed by `config/policy/diagnostic_policy.sdn` (`ED-T26`, `ED-T27`):

- **Pinned inputs only:** Severity schedules (warn-first rollout, edition/release promotion, profile escalation across `moderate` / `strict` / `robust` / `critical`, replacement guidance, and scoped exception rules) are resolved strictly from the pinned language edition, toolchain release date (or explicit `policy_as_of`), and active profile.
- **No wall-clock drift:** `DiagnosticRulePolicy` never reads the host wall clock during compilation or lint evaluation. Identical source, target, edition, and policy configuration produce an identical `policy_digest` today and in future builds.
- **Policy binding vs. lease fencing:** In `src/lib/common/task_runner/contracts.spl:38-73`, `AnalysisKeyV1` binds `(snapshot_id, scope_id, target_id, policy_digest, analyzer_profile)` so single-flight analysis jobs and admitted `DiagnosticBatchV1` caches never serve stale severities across policy edits, while keeping `lease_generation` and owner/attempt nonces (`AnalysisJobLeaseV1.lease_generation`, `owner_id`, `TaskRunnerAttemptV1.attempt`) strictly outside `analysis_key` (`ED-02`, `ED-09`). Underlying syntax/HIR/type facts remain reusable across policy changes without recomputing deep compiler passes.

### `DiagnosticBatchV1` Completeness vs. Clean Verdicts

Structured diagnostic consumers consume `DiagnosticBatchV1` (`src/lib/common/diagnostics/diagnostic_batch.spl`, `src/lib/common/diagnostics/diagnostic_v1.spl`, `src/lib/common/diagnostics/diagnostic_batch_v1_schema.sdn`), which separates **findings** from **execution completeness**:

| Batch Status / Coverage | Findings | Verdict Meaning |
|-------------------------|----------|-----------------|
| `Complete` (all requested rules/units finished) | `0` errors | Clean for the declared snapshot, target, `policy_digest`, and profile scope |
| `Complete` | `> 0` warnings/errors | Analysis succeeded; policy gate decides pass/fail from findings |
| `Partial` (e.g., parser error recovery, `ED-T06`) | Syntax/recovery hints | Useful local diagnostics, **not** a full semantic certificate |
| `Incomplete` / `TimedOut` / `Failed` / `Unavailable` | `0` (or partial) | **Never clean** (`ED-07`, `ED-T05`); missing or truncated analysis fails full-lint/assurance gates |

Empty diagnostic arrays (`diagnostics: []`) without a `Complete` terminal receipt, matching `snapshot`, and full requested scope coverage never certify error-free code.

---

## Best Practices

1. **Use Result for operations that can fail** -- file I/O, parsing, network calls
2. **Use Option for values that may be absent** -- lookups, search results
3. **Propagate with ?** instead of matching at every level
4. **Create domain-specific error types** for libraries and complex modules
5. **Handle errors at the appropriate level** -- propagate low, handle high
6. **Use validated constructors** (`fn new() -> Result<T, E>`) to prevent invalid state
7. **Prefer `??` for defaults** over matching on `Option` when you just need a fallback value
8. **Use `nil` in user code** -- `None` may appear in parser diagnostics or compatibility notes, but it is not the canonical public syntax
