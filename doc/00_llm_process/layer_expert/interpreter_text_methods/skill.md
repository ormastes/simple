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
- **The nil shows up one call later.** An unbound extern fails at its first
  use, never at the extern call. Examples: `rt_time_now_unix_micros` gave
  `invalid operands for <`, `rt_process_run_timeout` gave `indexing requires
  an array`, and `sys_get_args` gave `for loop over a non-iterable value`.
  To find the extern, run the spec with `SIMPLE_INTERP_TRACE=1` and read the
  last `[EE] Call user-fn fast-path name=` before the error. A fresh worktree
  needs its SCV cache seeded before a P4 `run`, or the run stops at
  `snapshot-chunk-publish-failed`. Bound 2026-12-01: `rt_secure_temp_dir_*`,
  `rt_time_now_unix_micros`, `rt_process_run_timeout`, `sys_get_args`. The
  census of what is still unbound is in
  `doc/08_tracking/bug/p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.
  Re-run it with `sh scripts/census/interpreter_extern_arm_census.shs --list`.
  Bound 2026-12-03 (`interpreter_io_runtime_abi`): 20 io_runtime file, dir,
  env, time and pid externs. Each arm passes through to a public or
  name-imported raw std facade (`sffi.io`, `io_runtime`, `sffi.env`,
  `process_ops`). Check arity and argument types first, and return `Err` on
  misuse, not nil. Do not bind an extern whose only wrapper re-resolves the
  tool or rewrites the path (`rt_process_run`, `rt_process_spawn_async_value`),
  since that is not a pass-through.
- **A bare trailing `-1` folds into the line above.** After an inline
  `if c: return 2` or a `val` line, a final `-1` is parsed as binary minus. The
  seed then returns nil or dumps core. Write `return -1`
  (`parser_bare_trailing_neg_literal_folds_prev_line_2026-07-27`).
- **Omitted defaulted fields.** `try_construct_struct` must fill every declared
  default the call omits, evaluated in the declaring module. Before
  2026-12-01, reading such a field gave `no such field`.
- **`use m.Enum` without braces.** `Enum.Unit` lowers to `Field(NamedVar)`,
  not `EnumLit`. The interpreter now builds the unit variant from the
  module's enum declaration. A payload-free variant can lower as `Tuple([])`,
  not only `Unit`. Pin cross-module shapes in
  `interpreter_backend_cross_module_spec` (`xm_run_importing`), since
  `gap_run` is single-module.

## Web script text

JS / DOM strings index UTF-16 code units; Simple `text` keeps its byte-offset and code-point rules.
The boundary type is decided in `doc/05_design/ui/web/simple_web_shared_execution.md` appendix R.4 b.
Read [simple_web_shared_execution](../../feature_expert/simple_web_shared_execution/skill.md) first; TODO ids 640 and up.
