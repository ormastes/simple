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

## text.to_int() is Option (2026-12-04)

Owner decision: text `to_int()` returns `i64?`, the same strict parse as `parse_int`
(`Some(n)` after trim and optional sign; `None` for empty, junk, or overflow).
Numeric `to_int`, text `to_i64`/`to_i32`, and `try_parse_int` are unchanged.

- Seed interpreter: `interpreter_method/string.rs` and `interpreter_helpers/method_dispatch.rs`.
- Seed HIR: a text receiver's `to_int` is typed `i64?` and renamed `parse_int`, so JIT/native reuse
  `rt_string_parse_int`. An `any` receiver is renamed `to_int_any_opt` (typed ANY) and lowers to
  `rt_any_to_int_opt` (text -> tagged int or NIL; number -> tagged int). The entry exists in both
  runtimes (`collections.rs`, `runtime_native.c`); the baremetal stubs do not carry it.
- Pure-Simple: `50.mir/_MirLoweringExpr/method_calls_literals.spl` (text arm via
  `mir_text_parse_int_alias_v1`, erased arm via `rt_any_to_int_opt`) and
  `70.backend/backend/interpreter_control.spl`.
- Callers write `s.to_int() ?? 0`; a char code is `ch.char_code_at(0)`, never `ch.to_int()`.
- Specs: `test/01_unit/lib/text_to_int_option_spec.spl`, parity in
  `src/compiler_rust/driver/tests/jit_error_paths_parity.rs`.
- Seed `f43f68c218e` predates this and returns a bare `i64`: `"280".to_int().unwrap_or(7)` gives 35
  under `run`. Use seed `~/.cache/simple-interim-seed/bec67a7cec4/` or newer.
- An Option result is never `== nil`: test it with `.is_none()` (`json/path_ops.spl` and
  `cli/query_sem_query.spl` were fixed on 2026-12-04).

## UFCS receiver gate (2026-12-04)

`x.m()` falls back to a free `fn m(p0, ..)` found by name (`try_exec_ufcs_method`,
`interpreter_method/mod.rs`, and the nested-call fallback in `interpreter_helpers/method_dispatch.rs`).
`ufcs_receiver_accepted` (`interpreter_call/mod.rs`) rejects a primitive receiver (int, float, bool,
text) when `p0` is declared as a class or enum that the receiver is not. Without that check,
`byte.to_i64().to_hex()` bound to `to_hex(color: Color)`.
Untyped, generic, trait, and alias `p0` are not checked, and neither is an aggregate receiver.
The nested-call dispatcher now also has the Int/UInt `to_hex`/`to_bin`/`to_oct` builtins.
Tests: `test/01_unit/lib/int_to_hex_ufcs_spec.spl` and Rust `ufcs_receiver_type_gate_tests`.
