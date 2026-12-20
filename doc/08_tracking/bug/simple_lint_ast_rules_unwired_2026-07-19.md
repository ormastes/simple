# Production `simple lint` omits semantic AST rules

- **Status:** wait-verify (PARTIALLY FIXED / STAGE 4 QUALIFICATION PENDING).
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

## 2026-11-30 lane p3-y2: rules fire end to end; status is verification pending

Binary: a seed freshly built from `work/p3-y2-20261130`
(`cargo build --release --bin simple`, copied to `C:/dev/lanes/p3-y2-simple.exe`).
It reports `[engine-demotion] reason=lint-jit-parity-unproven` and runs
`src/app/cli/lint_entry.spl` interpreted. It is **not** a Stage 4 pure-Simple
binary.

Fixture: `C:/dev/lanes/p3-y2-scratch/lint_probe.spl`. It contains a star import,
a star export, a zero-parameter function returning `0`, and an
`out = out + [x]` loop. Command: `simple lint <fixture>`, which took 8m21s on
this host.

```
1:0  warning[W0406]  wildcard import 'use std.common.text.*'
2:0  warning[W0407]  wildcard export — prefer explicit named exports
4:0  error[STUB002]  trivial default integer (0) return (possible stub)
16:0 warning[COLL001] array concat in loop (O(n^2))
2:0  error[export_outside_init]
Found 2 error(s), 3 warning(s)
```

So the production CLI path does run the parsed semantic leaves this record
named: STUB002, COLL001, and the wildcard import/export pair. The "remaining
fix" (wildcard leaves through the CLI) shows up at runtime. W0406 comes from the
EasyFix owner and W0407 from `check_star_export_file`.

Not exercised: ARG001/ARG002 (parameter-count threshold). The fixture had a
call-arity mismatch, which is not what ARG001 checks, so it gives no evidence
either way. Kept as **fix-implemented-verification-pending**, because Stage 4
qualification is still the unmet acceptance bar.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/compiler/lint/lint_cli_stub_impl_contract_check.spl`: PASS (`STUB001`/`STUB002`).
- `test/01_unit/compiler/lint/lint_cli_argument_count_contract_check.spl` and `lint_cli_wide_public_contract_check.spl`: FAIL (`entry_and_fixes.spl` demotes `ParsedStructural`/`SourcePattern` `Deny` -> `Warn`).
- `test/01_unit/compiler/lint/lint_cli_collection_dtyp_contract_check.spl`: FAIL (`src/compiler/35.semantics/lint/duplicate_typed_args.spl:96` nil `.len`).
- `test/01_unit/compiler/lint/lint_cli_star_export_contract_check.spl` and `test/03_system/app/lint_cli_contract_spec.spl`: timed out (>50s).
- `test/01_unit/app/lint_cli_session_contract_spec.spl`: 6/8 PASS (2 unrelated `lint_checks.spl` drift failures).
- Pending: Stage 4 binary qualification and ARG00x end-to-end verification.
