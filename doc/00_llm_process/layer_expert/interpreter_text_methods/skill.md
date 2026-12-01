# Interpreter Text Methods — Layer Expert

## Boundary rule

Text-method dispatch must preserve each argument's semantic type. Blanket text
coercion is invalid for mixed-signature methods such as
`split(separator: text, limit: i64)`.

## Cross-engine parity

When changing a text method, inspect the pure-Simple interpreter, pure-Simple
MIR/native lowering, and every live Rust interpreter dispatcher. Exact tests
must include a nonliteral argument; adjacent tests must include Unicode and an
edge separator or limit.

## Admission

Rust unit tests decide Rust dispatch only. Interpreter/native language closure
requires the same focused SSpec on a provenance-admitted pure-Simple Stage 4
CLI; seeds and stale deployed binaries are diagnostic, not closure evidence.

## Traps (2026-12-01)

- **Spelling aliases.** The pure-Simple interpreter's text table
  (`interpreter_control.spl`) had `to_lower`/`to_upper` but not `lower`/`upper`.
  The seed accepts both spellings, and std uses `.lower()` in 319 files. P4 failed
  with `unresolved method call: lower (receiver kind text)`. When the seed accepts a
  spelling that std uses, give it an arm here.
- **Unbound externs read as nil.** An extern with no arm in
  `interpreter_run_abi.spl` runs its empty body and returns `Value.Nil`, so a
  text-typed result (`rt_platform_name`) then fails at its first method call.
  Pin each new arm with a `gap_run` example that calls the extern from source,
  not only a direct `interpreter_run_abi` call.
  Bug: `doc/08_tracking/bug/p4_interpreter_rt_platform_name_silent_nil_2026-12-01.md`.

## Web script text

JS / DOM strings index UTF-16 code units; Simple `text` keeps its byte-offset and code-point rules.
The boundary type is decided in `doc/05_design/ui/web/simple_web_shared_execution.md` appendix R.4 b.
Read [simple_web_shared_execution](../../feature_expert/simple_web_shared_execution/skill.md) first; TODO ids 640 and up.
