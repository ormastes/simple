# BUG: native path — `.push()` on untyped arrays fatal + `[""; N]` fill-literal emits invalid IR

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — in-body 'Resolved in source' for all three facets; concat-forwarding execution pending

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

**Status (2026-07-15):** source implemented for all three facets. Historical
native evidence covers push/fill; strict concat-forwarding execution remains
pending.

## Symptom 1: .push() unresolved

`.push()` on an untyped array receiver is a fatal `unresolved method call` —
the untyped-receiver runtime fallbacks cover string methods
(len/starts_with/ends_with/substring) but no array mutators exist
(`rt_array_push` interception analog).

## Symptom 2: fill-literal invalid IR

`[""; N]` fill-literals emit invalid LLVM IR: the `rt_array_repeat` result is
mis-typed `ptr` by `translate_copy_move`
(`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:619`).

## Verification note 2026-11-25 (release/1.0.0 tip, worktree wt-p2w4-aj)

STALE-CLOSED confirmed. All three source facets verified present by code
inspection at the release/1.0.0 tip:

- Array-push lowering for untyped receivers exists in the MIR layer
  (`src/compiler/50.mir/mir_lowering_stmts.spl:1117-1249`,
  `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl:313,1909`
  emit `rt_array_push` calls).
- The fill-literal IR typing fix is in place: `rt_array_repeat` is declared
  `ptr @rt_array_repeat(i64, i64)` at
  `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl:219`
  with the Bug #149 comment explaining the pointer typing.
- The concat-forwarding gate script
  `scripts/check/check-native-concat-string-array-forward.shs` exists; its
  execution still requires the bootstrap `libsimple_native_all.a` provider
  and remains pending, as the header states.

Spec/gate execution on this Windows host is environment-blocked: the pinned
`bin/simple.exe` (Rust seed v1.0.0-rc.1) rejects the
`@representation_boundary` decorator added tree-wide by cfd89933699, so
`bin/simple.exe test` fails at HEAD independent of this bug. Verified by
inspection; limit stated.

## Symptom 3: string-concat result dropped crossing rt_native_build

A string-concat result passed through `extract_rt_string_array` into
`rt_native_build` vanished (injected token lost; the build silently flipped to
a full 10862-file compile — the wrong-entry default in
`rt_native_build_silent_wrong_entry_default_2026-07-11.md` compounding).

**Resolved in source:** text `+` lowers to `rt_strcat_tagged`, whose C owner
returns a registered tagged `RtCoreString`; the pure-Simple runtime mirrors the
same ABI via `rt_string_concat`. The real Rust `extract_rt_string_array`
consumer is covered by
`scripts/check/check-native-concat-string-array-forward.shs`, using
`rt_execute_native` to distinguish a preserved concat argument from a dropped
one under default LLVM and explicit Cranelift. Execution requires the bootstrap
`SIMPLE_RUNTIME_PATH/libsimple_native_all.a` provider and remains pending.

## Context

All three blocked the pure-Simple `--entry` injection in bootstrap_main.spl
(#138 Phase 2, reverted). Fix direction: add rt_array_push interception for
Unresolved receivers; type rt_array_repeat results as tagged i64 in
translate_copy_move; root-cause the concat drop in extract_rt_string_array.

