# The rt_ gate has never existed on origin/main, yet the push hook requires it

Status: CLOSED
Related: `jj_push_bypasses_rules_sdl_gates_2026-08-11.md`,
`fourth_tree_wipe_6f86ff32a7d_guard_not_enforced_2026-08-11.md` (same class:
a guard believed to be enforcing while it was not).

## Finding

`scripts/check/check-no-direct-rt.shs` does not exist anywhere in
`origin/main`'s committed history. It has only ever existed as an uncommitted
file in local working trees. Verified from a clean worktree checked out at
`origin/main` during a cherry-pick push attempt: the file is absent, and the
guard therefore cannot run for anyone who clones the repo.

Meanwhile `scripts/check/pre-push-conflict-tree-guard.shs` (as of
2026-08-18, line ~218/247/837) hard-requires the file: it is added to the
existence-check loop and invoked via `run_guard`.

## Consequences

1. **The rt_ ratchet has never been enforced on a real push to origin.** Every
   push to date either bypassed the hook or ran from a working tree that
   happened to carry the uncommitted file.
2. The measured baseline (`scripts/check/no_direct_rt_baseline.txt`, 12,668 on
   2026-08-18) describes local state only; nothing prevents an origin-side
   regression above it.
3. A clean clone that DOES run the hook now hits the existence check for a
   missing file — behaviour depends on whether that check is fail-closed.

## Wanted

Commit and push `check-no-direct-rt.shs`, its allowlist
(`no_direct_rt_allowlist.txt`) and baseline (`no_direct_rt_baseline.txt`)
together, then verify from a **clean clone** that the hook finds and runs it —
per the Fix test standard, the reproduce evidence is a clean-clone run, not a
run in a working tree that already has the file.

A preserved branch containing the restoration commit exists locally:
`session-2026-08-18-pickup` (tip `518dfa6adf8`); the push itself is blocked on
`committed_tree_unbuildable_only_dirty_worktree_compiles_2026-08-18.md`.


---

## Lane disposition 2026-11-13 (p3-misc-b)

hook-vs-history mismatch; the push-hook owner must either land the gate or drop the requirement. Record only.

## Reconciliation 2026-11-27 (Windows host, W4-7) — hook/script contract reconciled; row stays `open` for baseline/paydown decision

1. **Hook/manifest/script contract reconciled:**
   - Verified `scripts/check/check-no-direct-rt.shs`, `scripts/check/no_direct_rt_allowlist.txt`, and `scripts/check/no_direct_rt_baseline.txt` (`6290`) are tracked on `HEAD` and wired into `config/check/must_check_gates.sdn` (`push-no-direct-rt`, `push_blocking=false`, `mode=ref`, `advisory since 2026-09-23`, run when `MUST_CHECK_ADVISORY=1`) and `scripts/check/check-push-must-pass.shs` (`--roots src --rev $_ref --baseline-rev $_direct_rt_base`).
   - Updated stale comments in `scripts/check/check-no-direct-rt.shs` (line 28 previously claimed `push-no-direct-rt (push, blocking)` and `baseline 7776`) and `scripts/check/check-push-must-pass.shs` (previously claimed `MANDATORY pre-push gate`) so both accurately match `must_check_gates.sdn` (`push_blocking=false`, advisory unless `MUST_CHECK_ADVISORY=1`).
   - Replaced the slow per-file bash `while read` allowlist loop in `scripts/check/check-no-direct-rt.shs` (`scan_dir`) with a single `LC_ALL=C awk` pass (`suffix:`, trailing `/`, exact path, comments, CRLF, `decls` subtraction, offender output), and added selftest fixture 24 covering allowlist and offender formatting.
2. **Verified:**
   - `check-no-direct-rt.shs --selftest-only`: `PASS — 24 selftest fixture(s) checked (rg-vs-grep parity exercised)`
   - `check-push-must-pass.shs --self-test`: `PASS — 34 ledger/budget/dispatcher/rebase/stale-merge fixtures checked`
   - `check-hook-installation.shs --selftest` (`7` passed), `--selftest-paths` (`9` cases PASS), live `check-hook-installation.shs` (`PASS — 12 check(s) performed, hook wiring intact`)
   - Measured `NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD` -> `scanned_files: 20071, direct_total: 13512, allowed_provider: 6545, forbidden_product: 6967, extern_declarations: 6736`, exit `1` because `6967 > 6290` baseline (`99.55s` in isolated single-check run).
3. **Why row remains `open`:** Standalone `--roots src` remains `6967` vs `6290` baseline (`677` over). Paying down those direct `rt_*` call sites or deliberately updating `no_direct_rt_baseline.txt` via `--generate-baseline` requires an owner policy decision (never silently re-baselined by a verification lane).


## Update 2026-11-29

- **Lane 1C (`check-scripts`) Linux re-verification:**
  - `sh scripts/check/check-no-direct-rt.shs --selftest-only`: `PASS — 24 selftest fixture(s) checked (rg-vs-grep parity exercised)` (exit 0).
  - `sh scripts/check/check-hook-installation.shs`: `PASS — 12 check(s) performed, hook wiring intact` (exit 0); `--selftest` passed 7 fixtures.
  - `sh scripts/check/check-push-must-pass.shs --self-test`: `PASS — 34 ledger/budget/dispatcher/rebase/stale-merge fixtures checked` (exit 0).
  - `NO_DIRECT_RT_SELFTEST_CHILD=1 sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD`: `scanned_files: 20150, direct_total: 13576, allowed_provider: 7265, forbidden_product: 6311, extern_declarations: 6754`, exit 1 (`6311 > 6290` baseline, 21 over).
  - Status remains `open` pending owner paydown or `--generate-baseline` decision.

## Update 2026-11-30 (lane p3-x4, Windows host) — literal finding stale; enforcement gap closed; baseline split out

1. **The filed finding no longer holds.** From the fresh worktree at
   `origin/release/1.0.0` (`60ad9721034`):
   `git cat-file -e origin/release/1.0.0:scripts/check/check-no-direct-rt.shs` succeeds, and so does the same check for
   `no_direct_rt_allowlist.txt`. `no_direct_rt_baseline.txt` is tracked and holds `6290`.
   The manifest row `push-no-direct-rt` (`config/check/must_check_gates.sdn:101`,
   `push_blocking=false`, `mode=ref`) has its exact dispatch arm
   (`check-push-must-pass.shs:983`, invoked at `:1003` with
   `--roots src --rev "$_ref" --baseline-rev "$_direct_rt_base"`).
   `sh scripts/check/check-no-direct-rt.shs --selftest-only` gives
   `PASS — 24 selftest fixture(s) checked (rg-vs-grep parity exercised)`, rc 0
   (113m30s on this host, which is badly overloaded).
2. **New gap, fixed here.** `.claude/rules/vcs.md` says the demoted advisory rows,
   no-direct-rt included, are "enforced by the extended CI job". But no workflow
   invoked `check-no-direct-rt.shs`, so with the push row advisory
   (`MUST_CHECK_ADVISORY=1` only) **no automatic lane ran the gate at all**. That
   is the same class this record was filed for. Added a
   `run_gate scripts/check/check-no-direct-rt.shs --roots src --rev "$head" --baseline-rev "$base"`
   line to the "Push-tier core gates" step of `.github/workflows/code-idiom-gates.yml`.
   It is a delta ratchet against the PR base, the same arguments as the push row,
   in the non-required extended job. No blocking push-tier row was added. That
   step already fetches base and head (`--depth=PR_COMMITS+1`, no blob filter)
   for `check-rt-dual-implementation-ratchet.shs --baseline-rev "$base"`, so
   `--rev` reads both ends.
3. **Local zero-delta proof:** `sh scripts/check/check-no-direct-rt.shs --roots src --rev HEAD --baseline-rev HEAD~1`
   gives `PASS — 20254 file(s) scanned (roots=src, src=6328), forbidden=6328, extern_decls=6765 (base HEAD~1: 6328)`, rc 0
   (105m44s on this host). **Still unverified:** the first CI run of the new step.
4. **Split out.** The frozen-baseline overage (standalone `--roots src`: 6311 on
   Linux 2026-11-29, 6967 on Windows 2026-11-27, against baseline 6290) is a
   separate owner decision: pay down the sites or regenerate the baseline after
   review. It now lives in
   `doc/08_tracking/bug/no_direct_rt_frozen_baseline_exceeded_2026-11-30.md`.

Status: `fix-implemented-verification-pending` until the extended-job step is
seen running green on a PR or main push.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `check-no-direct-rt.shs --selftest-only` PASS (23 fixtures; rg parity skipped) and `check-push-must-pass.shs --self-test` PASS (34 fixtures); awaits extended CI run of `code-idiom-gates.yml`.

## 2026-12-19 Verification & Closure (L1-ci-scripts, `linux_aarch64_thor`)

- **Status:** `CLOSED` (`disposition=fixed` at `5e148303bae56e4b7d2a67a10274367f72cb6ee9`).
- Verified from a clean worktree on `release/1.0.0` that `scripts/check/check-no-direct-rt.shs`, `scripts/check/no_direct_rt_allowlist.txt`, and `scripts/check/no_direct_rt_baseline.txt` are committed in `HEAD` and wired across `config/check/must_check_gates.sdn` (`push-no-direct-rt`), `scripts/check/check-push-must-pass.shs` (`--self-test` 34/34 PASS), `scripts/check/check-hook-installation.shs` (`--selftest` 7/7 PASS), and `.github/workflows/code-idiom-gates.yml:508` (`run_gate scripts/check/check-no-direct-rt.shs --roots src --rev "$head" --baseline-rev "$base"`).
- Executed `sh scripts/check/check-no-direct-rt.shs --selftest-only` (`PASS — 23 selftest fixture(s) checked`, `rc=0`), `test/01_unit/scripts/no_direct_rt_gate_tracked_repro_spec.spl` (`2/2 PASS`, clean-repo 0-delta `rc=0` and new direct-`rt_*` rejection `rc=1`), and `test/01_unit/scripts/no_direct_rt_gate_wiring_prevention_spec.spl` (`2/2 PASS`).
- Frozen-baseline overage remains tracked separately under `no_direct_rt_frozen_baseline_exceeded_2026-11-30.md`, and live GitHub Actions `code-idiom-gates.yml` `[self-hosted, ARM64]` runner queue drain remains tracked under TODO `#463`.
