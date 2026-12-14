# SVM-G Task D4 lowering pass — deferred subset (design §4.4)

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.

## 2026-11-25 — both gaps verified resolved on release/1.0.0

Verified 2026-11-25 (worktree wt-p3-bas, Windows x86_64, tracked self-hosted
`bin/simple.exe`, `SIMPLE_LIB=src`, `--mode=interpreter`):

- Both deferred gaps are implemented in
  `src/compiler/70.backend/svmg_lowering.spl`: `lower_print_int` (line 466,
  called from the `lower_print` non-string-literal arm at line 618) and the
  float-aware `assign_opcode(op, is_float, is_signed)` (line 306) mapping
  `Add/Sub/Mul/Div` to `OP_FADD` etc.
- `test/01_unit/compiler/backend/svmg_lowering_spec.spl`:
  `Results: 75 total, 75 passed, 0 failed` (exit 0). The spec also parses
  cleanly, so the 2026-09-13 "Unterminated f-string" blocker recorded in
  `svmg_lowering_spec_unterminated_fstring_parse_failure_2026-09-13.md` no
  longer reproduces on the current binary.
- `test/02_integration/svmg/conformance/conformance_suite_spec.spl`:
  `Results: 61 total, 61 passed, 0 failed` (exit 0).

This supplies the executed self-hosted acceptance the 2026-11-07 entry listed
as pending. Status: resolved. (The compiler/core/MCP gate sweep and release-PR
bookkeeping named there are separate pipeline steps, not part of this bug's
two-gap scope.)

## 2026-11-07 — both gaps under repair, execution qualification pending

Claim owner: `01a1afac/pure-svmg-d4`, isolated branch
`work/pure-svmg-d4-d88f`, source baseline
`9e39c485948e048933c6115785b36209be11b1af`.

The current repair implements both recorded gaps. Integer printing evaluates
its argument once, emits decimal i32/u32 values using existing VM instructions,
handles signed minimum and unsigned maximum, and reserves separate scratch
storage per print site. Float compound Add/Sub/Mul/Div select existing float
opcodes while unsupported float operators still produce a diagnostic.

Tests replace the two historical rejection expectations with actual generated
bytecode execution through the existing reference VM. Coverage includes exact
decimal output, typed local/expression/helper inputs, repeated execution of the
same print site, all four float operations and unsupported-type/operator
negatives. See the [repair design](../../05_design/runtime/svmg_d4_deferred_subset_completion.md)
and [ownership plan](../../03_plan/agent_tasks/svmg_d4_deferred_subset_completion.md).

**Status remains fixing.** Source review, test source and implementation are
not executable acceptance. The source-matched self-hosted tests, required
compiler/core/MCP verification and merged release PR remain pending. Historical
results below retain their original producer/scope and are not current PASS
evidence.

The first producer invocation reached MIR with 123/124 modules successful,
then rejected the driver at optional enum fields initialized with `nil`.
The existing language rule introduced by `94aa0d6b8046` requires `None`
in those safe enum payload slots; both the B60 producer and current source
enforce it. The driver and canonical spec now use `None` for those exact
optional fields. This corrects fixture syntax without changing the production
lowerer or bypassing safety checks. The failed invocation and its immutable
`81d2ba024e8` input remain retained; execution acceptance is still pending.

## Historical report and earlier qualification

Original status: 2 open, in-subset-but-not-yet-implemented gaps remain in
`src/compiler/70.backend/svmg_lowering.spl` (Task D4, test-body lowering to
SVM-G). Both fail fast with a diagnostic naming the gap — neither is silently
mis-lowered. This doc was reported missing by an earlier audit; this is its
first landing.

Design reference: `doc/05_design/runtime/gpu_remote_interpreter_architecture.md`
§4.4 ("Supported Simple subset for `interpreter(remote(gpu))` test bodies
(v1)"). §4.4 lists as in-subset: integer/float arithmetic and comparisons,
`if/elif/else`, bounded `for`, `while` (step-budget backstop), non-recursive
`fn` calls, fixed-size arrays, `print` of string literals and integers,
`expect(x).to_equal(y)`. As of this update, everything in that list is
implemented **except** the two items below.

## 2026-08-08 update — if/while/print-of-string-literal/float landed

`if/elif/else`, bounded `while`, `print` of a **string-literal** argument, and
float arithmetic/comparison are now implemented (`_Lowerer.lower_if`,
`lower_while`, `lower_print`, `expr_is_float` + `binop_opcode(op, is_float)` in
`svmg_lowering.spl`). Verified by
`test/01_unit/compiler/backend/svmg_lowering_spec.spl`
(`Results: 17 total, 17 passed, 0 failed`, up from 9; sabotage-probed: cross-
wiring the float `Add` opcode to the integer `OP_ADD` produced
`16 passed, 1 failed`, reverted back to 17/17). Conformance regression
(`test/02_integration/svmg/conformance/conformance_suite_spec.spl`) unaffected
at `61 total, 61 passed, 0 failed`.

## Open gap 1 — `print` of a non-string-literal argument (e.g. an integer)

- **File:line:** `src/compiler/70.backend/svmg_lowering.spl`, `_Lowerer.lower_print`
  (the `case _:` arm after the `HirExprKind.StringLit` case).
- **What's missing:** design §4.4 lists "`print` of string literals **and
  integers**" as in-subset. Only the string-literal half is implemented.
  Printing an arbitrary (possibly non-constant) `i32` value via `SYS_PUTC`
  requires runtime decimal-digit extraction (repeated `DIV`/`REM` by 10,
  reversing the digit order, handling the sign and the zero case) synthesized
  as bytecode at lowering time — a small but real sub-routine, not a
  one-line change.
- **Current behaviour:** fails fast with `"`print` of a non-string-literal
  argument (e.g. an integer) is in the design §4.4 subset but is not yet
  implemented by this D4 lowering pass"`. Proven by the spec case "rejects
  print of a non-string-literal argument (e.g. an integer)".
- **Unblock condition:** implement a `lower_print_int` helper that emits a
  digit-extraction loop (mirroring `lower_for`'s bounded-loop codegen
  pattern) into a fixed scratch DATA slot, then walks it in reverse emitting
  one `SYS_PUTC` per digit; special-case value `0` and negative values (emit
  `'-'` first, negate via `0 - v`, mind `i32::MIN`'s asymmetric range).

## Open gap 2 — compound assignment (`+=`/`-=`/etc) on a float-typed local

- **File:line:** `src/compiler/70.backend/svmg_lowering.spl`,
  `_Lowerer.lower_stmt`'s `HirStmtKind.Assign` arm (the `expr_is_float(target)
  or expr_is_float(value)` guard added 2026-08-08).
- **What's missing:** `assign_opcode(op: HirAssignOp) -> i64?` only maps to
  the nine integer opcodes (`OP_ADD`/`OP_SUB`/.../`OP_SHR`); there is no float
  variant. Using it unconditionally on a float local would silently reinterpret
  the local's f32 bit pattern as an i32 and emit the *integer* opcode — a
  real, dangerous mis-lowering (not caught by any assembler/VM-level check,
  since the VM has no concept of a slot's "declared" type). The guard added
  2026-08-08 turns that into an honest fail-fast instead.
- **Current behaviour:** fails fast with `"compound assignment (+=/-=/etc) on
  a float local is in the design §4.4 subset but is not yet implemented by
  this D4 lowering pass (assign_opcode only maps to integer opcodes)"`.
  Proven by the spec case "rejects compound assignment on a float local
  instead of silently emitting the integer opcode".
- **Unblock condition:** add a float-opcode variant of `assign_opcode`
  (`HirAssignOp.Add -> OP_FADD`, etc. — `Mod`/bitwise ops have no float
  opcode and should stay rejected even then, matching the `Binary`-op
  precedent) and route `compound_assign`'s call site through it the same way
  `binop_opcode(op, is_float)` already routes `Binary`.

## Verification commands

```
SIMPLE_TIMEOUT_SECONDS=0 bin/simple test test/01_unit/compiler/backend/svmg_lowering_spec.spl --no-session-daemon
SIMPLE_TIMEOUT_SECONDS=0 bin/simple test test/02_integration/svmg/conformance/conformance_suite_spec.spl --no-session-daemon
```

## Related

- `doc/00_llm_process/feature_expert/gpu_remote_lanes/skill.md` § "D4 update
  2026-08-08" — also records that `src/lib/common/svmg/ref_vm.spl` and its
  spec were found deleted from `main` (a sibling-commit clobber) at the start
  of this work and were recovered before any D4 edit.
- `doc/03_plan/agent_tasks/gpu_remote_interpreter_parallel_plan_2026-08-07.md` §5 Task D4.

## Triage 2026-09-13

Attempted to re-verify via the documented command
(`bin/simple test test/01_unit/compiler/backend/svmg_lowering_spec.spl --no-session-daemon`)
and found the spec file no longer PARSES at all on the deployed seed:
`error: compile failed: parse: ... Unexpected token: expected expression,
found Error("Unterminated f-string")` — zero examples execute, so the
documented "fails fast with a diagnostic naming the gap" behavior cannot be
re-confirmed right now. This is a distinct, newly-found defect (in the
lexer/parser, not in `svmg_lowering.spl`'s deferred-subset gating), filed
separately as
`doc/08_tracking/bug/svmg_lowering_spec_unterminated_fstring_parse_failure_2026-09-13.md`
since root-causing it needs bisection beyond this pass's per-bug budget.
Leaving this row OPEN as originally filed; the parse failure is tracked in
the new sibling doc.

## 2026-11-06 — spec drift: `svmg_lowering_spec` 9/17 -> 17/17

The lowering was correct (it does emit "...on float operands..."). The spec's
`expect_to_equal` helper built `HirExprKind.MethodCall(..., type_args: [])`, but
`MethodCall` has only `receiver, method, args, resolution` in
`hir_definitions.spl:635`. The extra field made the lowerer's
`MethodCall(_, _, _, _)` patterns miss, so every `expect(..).to_equal(..)` body
fell to the generic "unsupported expression construct" arm (also the cause of
the "array index out of bounds" failures). Fixed in the spec helper only;
no assertion changed.
