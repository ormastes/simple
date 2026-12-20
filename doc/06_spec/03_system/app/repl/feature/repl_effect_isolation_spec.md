# Persistent REPL Effect Isolation

> Verifies Gate 3 interactive REPL effect isolation: side-effecting statements (such as appending a line to a file) execute exactly once rather than being replayed on subsequent expressions, variable bindings persist across submissions, syntax errors preserve earlier bindings without crashing the session, and `:reset` clears session state cleanly.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Persistent REPL Effect Isolation

Verifies Gate 3 interactive REPL effect isolation: side-effecting statements (such as appending a line to a file) execute exactly once rather than being replayed on subsequent expressions, variable bindings persist across submissions, syntax errors preserve earlier bindings without crashing the session, and `:reset` clears session state cleanly.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-006 |
| Category | Developer Tools |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/repl/feature/repl_effect_isolation_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 3 interactive REPL effect isolation: side-effecting statements
(such as appending a line to a file) execute exactly once rather than being
replayed on subsequent expressions, variable bindings persist across
submissions, syntax errors preserve earlier bindings without crashing the
session, and `:reset` clears session state cleanly.

## Syntax
```simple
use app.repl.session.{ReplSession, repl_eval_submission}

val session = ReplSession.create(simple_bin, temp_path)
val r1 = repl_eval_submission(session, "val label = \"alpha\"")
val r2 = repl_eval_submission(session, "1 + 2")
session.reset()
```

## Operator workflow
```bash
bin/simple test test/03_system/app/repl/feature/repl_effect_isolation_spec.spl
```

## Compatibility and limitations
Uses `SIMPLE_BINARY` when set, falling back to `bin/local/simple` or `bin/simple`
for live execution of `ReplSession` submissions.

## Scenarios

### Persistent REPL effect isolation

#### side-effecting statement followed by read-only expression and syntax error

#### executes a file append exactly once, preserves bindings, and recovers from invalid syntax

- Initialize an isolated ReplSession and a clean probe file
- Load file I/O import and define a pure line-append helper
   - Expected: r_use.ok is true
   - Expected: r_fn.ok is true
- Bind a session value and execute a single file-append statement
   - Expected: r_bind.ok is true
   - Expected: session.has_binding("label") is true
   - Expected: r_append.ok is true
- Evaluate an unrelated read-only expression and verify no replay
   - Expected: r_expr.ok is true
- Submit invalid syntax and verify diagnostic without corrupting session bindings
   - Expected: r_bad.ok is false
   - Expected: r_bad.error != "" is true
- Evaluate an expression referencing earlier bindings to confirm session remains usable
   - Expected: r_after.ok is true
- Read probe file and assert exactly one line was appended
   - Expected: content equals `line-one\n`
- Reset session and verify bindings and declarations are cleared
   - Expected: session.has_binding("label") is false
   - Expected: session.render_show() equals `(no definitions)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 50 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Initialize an isolated ReplSession and a clean probe file")
val pid = getpid()
val probe_file = "/tmp/simple_repl_effect_probe_{pid}.txt"
val session_tmp = "/tmp/simple_repl_session_probe_{pid}.spl"
if file_exists(probe_file):
    file_delete(probe_file)
val session = ReplSession.create(_resolve_repl_runner(), session_tmp)

step("Load file I/O import and define a pure line-append helper")
val r_use = repl_eval_submission(session, "use std.io_runtime.{file_write, file_exists, read_file_text}")
expect(r_use.ok).to_equal(true)
val helper = "fn append_once(path: text, line: text):\n    val prev = if file_exists(path): read_file_text(path) else: \"\"\n    file_write(path, prev + line + \"\\n\")"
val r_fn = repl_eval_submission(session, helper)
expect(r_fn.ok).to_equal(true)

step("Bind a session value and execute a single file-append statement")
val r_bind = repl_eval_submission(session, "val label = \"line-one\"")
expect(r_bind.ok).to_equal(true)
expect(session.has_binding("label")).to_equal(true)

val r_append = repl_eval_submission(session, "append_once(\"{probe_file}\", label)")
expect(r_append.ok).to_equal(true)

step("Evaluate an unrelated read-only expression and verify no replay")
val r_expr = repl_eval_submission(session, "20 + 22")
expect(r_expr.ok).to_equal(true)
expect(r_expr.output).to_contain("42")

step("Submit invalid syntax and verify diagnostic without corrupting session bindings")
val r_bad = repl_eval_submission(session, "fn broken_syntax( :")
expect(r_bad.ok).to_equal(false)
expect(r_bad.error != "").to_equal(true)

step("Evaluate an expression referencing earlier bindings to confirm session remains usable")
val r_after = repl_eval_submission(session, "label + \"-ok\"")
expect(r_after.ok).to_equal(true)
expect(r_after.output).to_contain("line-one-ok")

step("Read probe file and assert exactly one line was appended")
val content = read_file_text(probe_file)
expect(content).to_equal("line-one\n")

step("Reset session and verify bindings and declarations are cleared")
session.reset()
expect(session.has_binding("label")).to_equal(false)
expect(session.render_show()).to_equal("(no definitions)")

session.cleanup()
if file_exists(probe_file):
    file_delete(probe_file)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
