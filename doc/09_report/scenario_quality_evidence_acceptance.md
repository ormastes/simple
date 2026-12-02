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
