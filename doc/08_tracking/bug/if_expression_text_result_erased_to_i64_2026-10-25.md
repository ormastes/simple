# Nested if-expression text result erased to i64 (runtime_compiler rt_dir) (2026-10-25)

**Status:** CLOSED (verified 2026-12-13 on rc-1.0.0-rc.74) — prior note: wait-verify

## Symptom
Phase 3 Stage 3 hello world (bypass route) after codegen: `Hosted native linking
failed: Runtime compilation failed: Required runtime source not found:
202444832811553/runtime_native.c`. 202444832811553 = 0xb81f5c58aa21, a tagged
text handle rendered as a decimal.

## Root cause
`compile_runtime_objects` (src/compiler/70.backend/backend/runtime_compiler.spl)
computed `val rt_dir = if strict: (if env: strict_dir()? else: find()) else: find()`.
In the Stage-2-compiled run-27e object the expression's static type was i64, so
`"{rt_dir}/{name}.c"` interpolated the handle as an integer and file_exists
failed. Same class as the struct if-expression in module_build.spl:571
(doc generic_extern_enum_arg_boxed_as_int_2026-10-25).

## Workaround (this change)
`var rt_dir: text` assigned in statement form: the strict + configured-source-root
case calls `native_runtime_strict_source_dir_v1()?` directly (exactly once, so its
real Err text still propagates), every other case uses `find_runtime_source_dir()`.
Same values and errors as the original if-expression in all four cases. (The first
port called find_runtime_source_dir() unconditionally first; review found that its
Err->"" consumed the sticky authority failure, so the second `?` call reported
only "managed runtime authority previously invalidated". Fixed before landing.)
Evidence measured on the FIRST port (the review-fixed statement form is not
yet Stage-2-compiled): Stage-2 compiled object: defined-symbol set identical to the
run-27e object; Stage 3 hello world then links and runs ("hello stage3").

## Compiler fix (open)
MIR/HIR must keep the declared text type of a nested if-expression whose arm
contains `?`.

## Bug DB
DB reconciliation pending: no `bug_db.sdn` row was added for this ID in this change.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Workaround confirmed present at tip: `runtime_compiler.spl:866-871` assigns
`rt_dir` in statement form (strict `native_runtime_strict_source_dir_v1()?`
once, then `find_runtime_source_dir()`), exactly the review-fixed port this
record describes. The compiler fix (nested if-expression with `?` keeping its
declared text type) remains OPEN; reproducing it needs a Stage-2-compiled
producer, which this lane cannot build. No in-lane change.

## ARM64 Audit (2026-12-08, A2-V3)

- `test/01_unit/compiler/50.mir/if_merge_arm_types_spec.spl`: `8/8 PASS` (interpreter mode, ARM64).
- `test/01_unit/language/if_expr_text_result_spec.spl`: `5/5 PASS` (interpreter mode, ARM64).
- `test/01_unit/compiler/50.mir/if_expr_text_merge_slot_type_spec.spl`: timed out at 60s (`exit 124`) in seed interpreter.
- Disposition: `wait-verify` (gated on Stage-2/3 native verification).
