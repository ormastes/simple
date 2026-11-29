# Production `simple lint` omits semantic AST rules

- **Status:** PARTIALLY FIXED / STAGE 4 QUALIFICATION PENDING.
- **Observed:** the CLI `Linter` registers ARG/STUB codes but its `lint_source` path only executes line/source and EasyFix checks. A zero-parameter default-return function can exit clean without STUB002.
- **Cause:** production lint and query diagnostics use different adapters over the shared `compiler.semantics.lint.*` leaves; neither adapter was a whole shared owner.
- **Implemented slice:** the CLI-owned lint path parses once and translates
  ARG001/ARG002, COLL001-COLL008, and STUB001/STUB002 into configured `LintResult` values with
  parser-backed source lines, and runs W0404 through its file-aware checker as
  one module-level line-1 result with `visibility_boundary` configuration and
  facade suppression. The generic `pass_todo` check stays the STUB003
  owner so that placeholder is emitted once. Generic in-process
  `Linter.lint_source` remains parser-free because parsing resets shared
  compiler AST state. The unified CLI fallback uses that same canonical
  lint-command owner. The existing EasyFix rule remains the sole public DTYP
  owner, while the query/LSP semantic leaf now ignores named calls.
- **Remaining fix:** route wildcard-import/export semantic leaves through the
  CLI-owned parsed adapter, then qualify the exact fresh Stage 4 binary.


---

## Lane disposition 2026-11-13 (p3-misc-b)

partially fixed / stage-4 qualification pending per in-file status; owner: lint lane.

## 2026-11-29 p3we lane — BLOCKED

Remaining work (route wildcard-import/export leaves through the parsed adapter) requires a fresh
Stage 4 binary qualification, which is unavailable on this host. Status unchanged: open.

## Update 2026-11-29

- **Lane:** `lint-doctest` (`work/p3-app-lint-doctest-20261129`) — **VERIFIED PARTIALLY FIXED / KEPT OPEN**.
- **Source check (`src/compiler/90.tools/lint/_LintMain/entry_and_fixes.spl`):**
  - `lint_cli_append_parsed_results` already wires `check_argument_count` (`ARG001`/`ARG002`), `check_collection_patterns` (`COLL001-008`), `check_stub_impl` (`STUB001`/`STUB002`), `check_required_comment` (`REQC00x`), `check_star_export_file` (`W0407`), `check_wide_public_file` (`W0404`), `check_semantic_api_decls_for_package` (`primitive_api`), and `check_option_me_call_source`.
  - Per `test/01_unit/compiler/lint/lint_cli_star_export_contract_check.spl`, `W0406` (`star_import`) stays owned by the EasyFix rule (`lint_star_import.spl`) rather than adding a duplicate parsed `W0406`.
- **Blocker:** No Stage 4 `bin/release/` binary is available in this seed-only worktree (`bin/simple` is interim seed `f43f68c218e`; direct `SIMPLE_LIB=src bin/simple test/01_unit/compiler/lint/lint_cli_star_export_contract_check.spl` aborted with `error: called unwrap on None` / exit 134 under seed aggregate typing).
- **Status:** `open` -> `open` (shard `doc/08_tracking/bug/db/simple_lint_ast_rules_unwired_2026-07-19.sdn` created and sealed; pending Stage 4 binary qualification).
