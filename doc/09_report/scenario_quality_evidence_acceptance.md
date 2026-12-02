# Scenario Quality Evidence — Acceptance Report (`release/1.0.0`)

## M0 · Baseline & Environment Identity

- **Worktree branch:** `work/comment-fv2-slop-20261202`
- **Base commit (`origin/release/1.0.0`):** `688e113838fa55f5c9cbefb9a1439252f82f0c36` (descendant of plan baseline `43f4db9212ff5b3c44ac19526391178394b59edc`)
- **Host OS:** Windows (`x86_64`)
- **Simple runtime (tree-matching diagnostic binary):** `src/compiler_rust/target/release/simple.exe` (`Simple Language v1.0.0-rc.1`, `build-commit: 688e113838fa55f5c9cbefb9a1439252f82f0c36`, built with `clang-cl` on `x86_64-pc-windows-msvc`).
  - *Note on pure-Simple `p4` on host:* `current-essentials/out/windows-x86_64-p4/simple.exe` (`rc-1.0.0-rc.73`) timed out after 60s on Windows and is recorded as blocked by the Windows `rc139` native HIR crash in `qualification-status.sdn`. Committed `bin/simple.exe` (`1343b77bb`) predates `@representation_boundary`.
- **Lean / Lake toolchain:** `Lean (version 4.30.0, x86_64-w64-windows-gnu, commit d024af099ca4bf2c86f649261ebf59565dc8c622, Release)`, `Lake version 5.0.0-src+d024af0`.
- **Java / TLC (`tla2tools.jar`):** Not installed on host (`where.exe java` returned none). Live TLC process execution returns truthful `ToolUnavailable` on this host while Appendix A fixture parsing, replay, and freshness suites exercise pinned TLC2 2.19 outputs.

### Baseline Lexer & Comment Inventory
- `src/compiler/10.frontend/core/lexer_struct.spl` skips `#` comments during normal tokenization so ordinary compilation pays zero comment-allocation overhead.
- `src/compiler/35.semantics/lint/required_comment.spl` checks `REQC001`–`REQC004` (`pass_*`, dangerous keywords, `todo(...)`, wildcard match arms) via AST traversal.
- `src/compiler/90.tools/lint/_LintMain/` owns configurable rule levels (`config_and_model.spl`), cost tiers (`rule_cost_tier.spl`), and lint execution (`entry_and_fixes.spl`).

### Baseline Verification Results
| Check | Outcome | Timing | Notes |
|---|---|---:|---|
| `test/01_unit/app/lsp/code_action_edit_roundtrip_spec.spl` | PASS (6/6) | 2202 ms | `--no-db --no-session-daemon` |
| `test/01_unit/app/slop/native_view_spec.spl` | PASS (12/12) | 37662 ms | `@tag:in-development` explicit run |
| `test/01_unit/app/slop/evidence_view_spec.spl` | PASS (1/1) | 3725 ms | `@tag:in-development` explicit run |
| `test/01_unit/compiler/verification/verification_diagnostics_spec.spl` | PASS (5/5) | 927 ms | Focused FV2 diagnostics baseline |
| `test/03_system/compiler/formal_verification_2_0_spec.spl` | TIMEOUT (900s) | 900809 ms | Seed interpreter timeout importing 60+ compiler/verification modules |
| `bin/simple.cmd lint test/01_unit/app/lsp/code_action_edit_roundtrip_spec.spl` | PASS (exit 0) | — | `lint completeness: pass` |

### Frozen Schema Compatibility Fixtures
- `test/fixtures/scenario_quality_evidence/baseline/legacy_case_events.sdnstream`
- `test/fixtures/scenario_quality_evidence/baseline/schema_compatibility.sdn`


## Milestone Commits (`work/comment-fv2-slop-20261202` -> `release/1.0.0`)

| Milestone | Commit | Scope |
|---|---|---|
| M0 | `f7a1042f56a` | Baseline verification & frozen compatibility fixtures (`legacy_case_events.sdnstream`, `schema_compatibility.sdn`) |
| M1 | `035a367a726` | Implementation comment classifier (`IMPC001`), safe LSP predicate extraction, and Caret finish history (`simple.comment.finding-history/v1`) |
| M2 | `7dde2664a36` | Opt-in attempt observations & transitions, bounded scenario matrix join + reverse impact, Slop GUI/TUI/SPipe matrix |
| M3 | `a1fd9788666` | SSpec scenario property bindings (`simple.verification.scenario-property/v1`), writer coverage & axiom audits, Lean 4 publication proof |
| M4 | `91553b43a7b` | Appendix A `Publication.tla` fixtures, TLC analytic provider (`tlc_runner.spl`), trace replay (`tlc_trace_replay.spl`), freshness invalidator |
| M5 | *final commit on this branch* | Integrated defect lifecycle (`simple.slop.defect-lifecycle/v1`), Slop/Caret wiring, cross-feature system suite, design/arch docs, PR merge |

## M1–M5 Verification Evidence

| Check | Outcome | Timing / Output | Coverage |
|---|---|---|---|
| `test/01_unit/compiler/lint/implementation_comment_spec.spl` | PASS (5/5) | 1080 ms | C1–C2 classifier, SSpec body vs helper scoping, changed-range filtering |
| `test/01_unit/app/lsp/comment_extract_predicate_spec.spl` | PASS (4/4) | 5999 ms | C3 / Example A safe `extract_private_predicate`, withholding guards, unsaved overlay |
| `test/01_unit/app/caret/comment_finish_review_spec.spl` | PASS (2/2) | 1273 ms | C4 / Caret finish idempotency, cosmetic move vs reopen, `ProseCleanup` 0 structural credit |
| `test/01_unit/app/traceability/scenario_matrix_join_spec.spl` | PASS (2/2) | 6574 ms | S1 legacy `NotCollected`, parameterized attempts, unmapped hits, reverse impact |
| `test/01_unit/app/slop/scenario_matrix_view_spec.spl` | PASS (1/1) | 9690 ms | S2 / Example C GUI, wide/narrow TUI, SPipe agreement, late stale-revision rejection |
| `test/01_unit/app/slop/native_view_spec.spl` (post-M2) | PASS (12/12) | 38917 ms | Existing Slop native UI session/regression suite |
| `lean test/fixtures/verification/publication/PublicationFresh.lean` | PASS (exit 0) | Lean 4.30.0 | `'finish_preserves_fresh' depends on axioms: [propext]`; `PublicationFreshMutant.lean` uses `sorryAx` |
| `test/01_unit/compiler/verify/scenario_property_binding_spec.spl` | PASS (5/5) | 44788 ms | V1, V4, Example B missing retry writer, axiom/projection/monitor gates |
| `test/01_unit/compiler/verify/tlc_provider_and_replay_spec.spl` | PASS (3/3) | 7879 ms | V2, V3, V5 Appendix A TLC guarded (59 states / 25 distinct / depth 6) vs mutant counterexample, trace replay, 8-input freshness invalidation, host `ToolUnavailable` |
| `test/03_system/verification/scenario_quality_evidence_spec.spl` | PASS (3/3) | 9651 ms | End-to-end Examples A–C, S3 defect lifecycle & recurrence, P1 (`P1_LINT_MS=5`, `P1_MATRIX_MS=1313`) |
| `doc/06_spec` `_spec.spl` check | PASS (`0` files) | — | Zero executable `.spl` files placed under `doc/06_spec/` |
| Direct runtime call grep across M1–M5 `.spl` files | PASS (`0` hits) | — | Zero raw `rt_env_get`, `rt_process_run`, `rt_process_run_timeout` outside facades |

## Measured P1 Latencies (Interpreter Under `src/compiler_rust/target/release/simple.exe`)
- Incremental changed-range comment check (`check_implementation_comments_v1`): **5 ms** (`P1_LINT_MS=5`)
- First bounded scenario matrix join + `SlopSession.attach_matrix` (`query_scenario_matrix_v1` + widget tree update): **1313 ms** (`P1_MATRIX_MS=1313`)
