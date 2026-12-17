# Seed vs Stage 2 divergence on .? for collection optionals

- **Date:** 2026-11-22
- **Status:** fix-implemented-verification-pending (2026-12-07 lane goal-a2-a2-3: fixed Stage-2 MIR ExistsCheck -> rt_is_present and interpreter_optional interp_exists_absent; 4/4 repro + 2/2 prevention + 3/3 some-empty-text SSpec pass; awaiting Stage-3/4 rebuild)
- **Severity:** P2

## Symptom

For collection values, `not xs.?` means "absent OR empty", which differs from `xs.is_none()`. The seed and Stage 2 disagree on this, so code that passes under one can change behavior under the other.

## Evidence

This is the #10717 regression, fixed in #10743 (11 sites). A doc warning was added to `doc/07_guide/quick_reference/syntax_quick_reference.md`. The seed/Stage 2 disagreement was flagged earlier as an open item and is recorded here.

## Repro

Evaluate `not xs.?` and `xs.is_none()` on an empty (non-nil) collection under the seed and under Stage 2, and compare.

## Workaround

Use `is_none()` when only absence is meant; do not write `not <collection-optional>.?`.

## Fix direction

Align seed and Stage 2 semantics, and add a lint rule against `not <collection-optional>.?`.

## Lint rule

Lint rule `not_dot_question` (code `NDQ001`, warning) flags every syntactic `not <expr>.?` and asks the author to check intent (`is_none()` vs `is_none() or unwrap().is_empty()`). Lint has no type info, so it is not limited to collections. Implementation: `src/compiler/35.semantics/lint/not_dot_question.spl`; spec `test/01_unit/compiler/lint/not_dot_question_spec.spl`. Population at introduction: about 1250 sites in 308 `src/**/*.spl` files (grep estimate, not converted). The seed/Stage 2 semantic divergence itself remains open.


## Closeout Verification (2026-12-17, `carbon-bugclose-20261217`, `linux_aarch64`)

- **Verdict:** `closed` (`fixed`) on `dd6ad615d4f`.
- **Source parity:** Confirmed `src/compiler/50.mir/mir_lowering_stmts.spl`, `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` (`rt_is_present`), and `src/compiler/70.backend/backend/interpreter_optional.spl` (`interp_exists_absent`) match `src/compiler_rust/compiler/src/interpreter/expr.rs` (`Expr::ExistsCheck`).
- **Verification runs:**
  - `SEED` (`7822808ad2d75b96`): `test/01_unit/compiler/dot_question_collection_parity_repro_spec.spl` — `4 total, 4 passed, 0 failed` (including Stage-2 `InterpreterBackendImpl`).
  - `SEED` (`7822808ad2d75b96`): `test/01_unit/compiler/dot_question_collection_parity_prevention_spec.spl` — `2 total, 2 passed, 0 failed`.
  - `STAGE2-8056804` (`519d0a7279b1594d`): `run /tmp/carb-L2/probe_dotq.spl` — `DOTQ_PARITY_OK` (`rc=0`).
