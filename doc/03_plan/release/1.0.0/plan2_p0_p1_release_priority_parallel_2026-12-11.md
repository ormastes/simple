# Plan 2 — P0/P1 Release Priority (Parallel Execution Replan)

Baseline: `release/1.0.0 @ 7dfdc5d890bcc08165a690383caa75f53a71683d`, December 11 2026, 10:15 KST.
Scope: 36 open, unreserved Plan 2 records (`2` P0 TODOs, `4` P1 Bugs, `30` P1 TODOs) from the five-plan release split (386 total available across Plans 1–5).

## Queue Policy & Closure Contract

- Only valid rows with status `open` are assigned; blocked, fixing, verification-pending, workaround, and deferred records remain in their original trackers.
- Each active item is claimed under session `antigravity-win-rel100-736605f6` via `scripts/check/bug-claim.shs` and `scripts/check/todo-claim.shs` before editing so concurrent sessions do not duplicate work.
- External/special-environment rows (`#759` `Environment: yes`, `#913` `Environment: yes` Linux signed `.so`/`memfd` E2E, plus `#1103` macOS ARM64) are postponed and remain `open` and unclaimed for other sessions/target hosts.
- Execution order: fix, Carbon-review, and merge all **4 P1 bugs (`B1`–`B4`, 1 dedicated agent per bug)** onto `release/1.0.0` **FIRST** before running P0/P1 TODO lanes.
- Every implementation PR passes full Carbon Review (`build-carbon-libs.shs --check-versions`, mandatory repo audits, SDN seal checks, exact diff review) and merges onto `release/1.0.0`.

## Parallel Lane Assignment (8 Concurrent Subagent Lanes + Stage-3/4 Bootstrap)

| Lane | Priority | Isolated Worktree | Assigned Plan-2 Records | Disjoint Owned Scope | Landing Wave |
|---|---|---|---|---|---|
| **B1** | P1 Bug (1st) | `rel100-p2-b1-erased` | `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209` | `src/compiler_rust/compiler/src/mir/lower/**`, `src/compiler_rust/compiler/tests/**`, `src/compiler/50.mir/**` | **PR-Plan2-Bugs** |
| **B2** | P1 Bug (1st) | `rel100-p2-b2-lambda` | `seed_lambda_early_return_not_judged_against_fn_slot_2026-12-10` | `src/compiler_rust/compiler/src/hir/lower/expr/**`, `src/compiler/30.types/**` | **PR-Plan2-Bugs** |
| **B3** | P1 Bug (1st) | `rel100-p2-b3-parser` | `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09` | `src/compiler/10.frontend/**`, `src/compiler/20.hir/**`, `doc/07_guide/quick_reference/syntax_quick_reference.md`, `test/01_unit/compiler/frontend/**` | **PR-Plan2-Bugs** |
| **B4** | P1 Bug (1st) | `rel100-p2-b4-ladder` | `phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26` | `scripts/bootstrap/build-next-phase-ci.shs`, `scripts/bootstrap/phase-ladder-linux-deadline.py`, `scripts/bootstrap/tests/phase-ladder-*` | **PR-Plan2-Bugs** |
| **T1** | P0 + P1 Maint | `rel100-p2-t1-maint` | **P0 `#952`**, **P0 `#953`**, `#954`, `#956`, `#963` | `doc/03_plan/release/1.0.0/release_maintenance_*`, non-B1..B4 tracker shards, `test_db` audit | **PR-Plan2-P0P1** |
| **T2** | P1 Types/Lint | `rel100-p2-t2-types-lint` | `#339`, `#341`, `#955` | `src/os/tools/net/wget_tool.spl`, leak-finder sites, `collection_plan*`, warning root-cause fixes | **PR-Plan2-P0P1** |
| **T3** | P1 Package | `rel100-p2-t3-pkg` | `#782`, `#784`, `#785`, `#786` | `src/lib/nogc_sync_mut/package/**`, `src/app/package/**`, `test/01_unit/lib/nogc_sync_mut/package/**` | **PR-Plan2-P0P1** |
| **T4** | P1 Compiler/SFFI/Sec | `rel100-p2-t4-sffi-jit` | `#731` (source repairs), `#758`, `#760`, `#761`, `#965` | `src/compiler/70.backend/**`, `src/compiler/95.interp/**`, `src/app/cli/native_build_main.spl`, `cache_host_authority_v1.spl`, credential specs | **PR-Plan2-P0P1** |
| **S34** | P1 Stage 3/4 Native | `rel100-bootstrap-closure-20261209` | `#1099`, `#347`, `#370`, `#727`, `#729`, `#738`, `#755`, `#756`, `#757`, `#762`, `#795`, `#905` | Native Windows Stage 3/4 bootstrap execution & qualification | **PR-Bootstrap-Closure** |
| **EXT / POSTPONED** | Special-Env Hold (Postponed) | *(Unclaimed)* | **`#759`** (`Environment: yes`), **`#913`** (`Environment: yes`, Linux signed `.so` + `memfd` CLI E2E), plus **`#1103`** (macOS ARM64) | Postponed and left open/unclaimed for other sessions & target hosts | Other Session / Host |

## Complete 36-Record Register

| Tracker | ID | Priority | Status at Baseline | Environment | Rebuild/Seed | Referenced Phase | Area/Scope | Assigned Lane |
|---|---|---|---|---|---|---|---|---|
| TODO | `952` | P0 | open | unconfirmed | unconfirmed | TBD | maintenance | T1 |
| TODO | `953` | P0 | open | unconfirmed | yes | 2 | maintenance | T1 |
| Bug | `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209` | P1 | open | unconfirmed | unconfirmed | TBD | unclassified | B1 |
| Bug | `phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26` | P1 | open | unconfirmed | yes | 1,2 | unclassified | B4 |
| Bug | `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09` | P1 | open | unconfirmed | yes | 2 | unclassified | B3 |
| Bug | `seed_lambda_early_return_not_judged_against_fn_slot_2026-12-10` | P1 | open | unconfirmed | yes | TBD | unclassified | B2 |
| TODO | `1099` | P1 | open | unconfirmed | yes | 2,3 | compiler | S34 |
| TODO | `1103` | P1 | open | unconfirmed | yes | TBD | release | EXT (macOS) |
| TODO | `339` | P1 | open | unconfirmed | unconfirmed | TBD | type_system | T2 |
| TODO | `341` | P1 | open | unconfirmed | yes | TBD | compiler | T2 |
| TODO | `347` | P1 | open | unconfirmed | yes | 4 | compiler | S34 |
| TODO | `370` | P1 | open | unconfirmed | unconfirmed | TBD | build | S34 |
| TODO | `727` | P1 | open | unconfirmed | yes | 3,4 | compiler | S34 |
| TODO | `729` | P1 | open | unconfirmed | yes | 2 | compiler | S34 |
| TODO | `731` | P1 | open | unconfirmed | yes | 3 | compiler | T4 + EXT (Linux) |
| TODO | `738` | P1 | open | unconfirmed | yes | 2,3,4 | compiler | S34 |
| TODO | `755` | P1 | open | unconfirmed | yes | 3 | compiler | S34 |
| TODO | `756` | P1 | open | unconfirmed | yes | 3 | compiler | S34 |
| TODO | `757` | P1 | open | unconfirmed | yes | 3 | compiler | S34 |
| TODO | `758` | P1 | open | unconfirmed | yes | TBD | compiler | T4 + S34 |
| TODO | `759` | P1 | open | yes | yes | 3 | compiler | EXT / POSTPONED |
| TODO | `760` | P1 | open | unconfirmed | unconfirmed | TBD | jit | T4 |
| TODO | `761` | P1 | open | unconfirmed | unconfirmed | TBD | compiler | T4 |
| TODO | `762` | P1 | open | unconfirmed | yes | TBD | compiler | S34 |
| TODO | `782` | P1 | open | unconfirmed | unconfirmed | TBD | package | T3 + S34 |
| TODO | `784` | P1 | open | unconfirmed | unconfirmed | TBD | package | T3 + S34 |
| TODO | `785` | P1 | open | unconfirmed | yes | TBD | package | T3 + S34 |
| TODO | `786` | P1 | open | unconfirmed | unconfirmed | TBD | package | T3 + S34 |
| TODO | `795` | P1 | open | unconfirmed | yes | 3 | compiler | S34 |
| TODO | `905` | P1 | open | unconfirmed | yes | 4 | sffi | S34 |
| TODO | `913` | P1 | open | yes | yes | 4 | lib | EXT (Linux) |
| TODO | `954` | P1 | open | unconfirmed | unconfirmed | TBD | maintenance | T1 |
| TODO | `955` | P1 | open | unconfirmed | unconfirmed | TBD | maintenance | T2 |
| TODO | `956` | P1 | open | unconfirmed | unconfirmed | TBD | maintenance | T1 + S34 |
| TODO | `963` | P1 | open | unconfirmed | unconfirmed | TBD | maintenance | T1 + S34 |
| TODO | `965` | P1 | open | unconfirmed | unconfirmed | TBD | security | T4 |
