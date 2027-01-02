# macOS `release/1.0.0` Full Handover (Wave 1 to Wave 4)

**Date:** 2027-01-02
**Status:** Open — all remaining macOS waves (1 through 4) transferred to the remote Apple Silicon Mac SDK-CI host. The originating Apple M4 Mac has stopped; it runs no further builds.
**Target Branch:** `release/1.0.0`
**Supersedes for Wave 1:** [macos_release_1_0_0_wave2_to_wave4_handover_2027-01-01.md](macos_release_1_0_0_wave2_to_wave4_handover_2027-01-01.md). That document stays authoritative for the Wave 2, Wave 3 and Wave 4 runbook, the 18-item inventory (section 5), and the tracking v2 closure checklist (section 7). This document adds Wave 1 and the revised handoff boundary.

---

## 1. Why Wave 1 Is Handed Over

Originating host: Apple M4, 24 GB RAM, macOS 26.5, frozen worktree `/Users/ormastes/work/rel100-web-2d-layering` at `9c0942db532b32bba7c4fcaaef4743b5d6adc4c8`.

| Step | Result |
|---|---|
| Stage 1 (Rust seed) | DONE, 9m17s |
| Stage 2 build (pure-Simple compiler) | DONE, 1h40m28s, `candidate_sha256=6693c0e822027c4cef990762e9d385bcfd3b4dd20bc9d6e731e9347890dd18f3` |
| Stage 2 admission (`admit-built-stage2-compiler-tests.shs`) | **REJECTED, exit 1 after 17h13m** (2026-12-31T21:57Z to 2027-01-01T15:10Z) |

Admission failure facts:
- The `compiler_cli_build` row (full CLI rebuild by Stage 2, `file -> obj`, not phased) was killed by the 61,200 s row timeout at 23:58 KST. The build log (about 100 MB) has **zero** `[ERROR]`, `status=CRASH`, or `failed=[1-9]` lines.
- Progress at kill: about 3,760 of 4,733 surface files, 942 object files, in MIR/LLVM lowering of heavy compiler modules.
- Downstream rows never ran, so the verifier reported missing PASS rows for `compiler_cli_build`, `compiler_bootstrap_tests`, `interpreter_interpreter_tests`, and `loader_interpreter_tests`.
- Memory admission clamped the build to 1 or 2 file workers on 24 GB, which multiplies the cost of the slow modules below.

Conclusion: the failure is a throughput problem, not a correctness crash. It reproduces bug `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` (timeout flavor).

---

## 2. Revised Handoff Boundary

| Item | Decision |
|---|---|
| Binary transfer | **None.** The remote Mac uses its own toolchain and builds its own Stage 1 and Stage 2. The originating Stage 2 is not portable because `resume-stage3-from-admitted.sh` checks `source-inputs-before.txt`, `git-state-before.env`, and `tool-authority-before.txt` byte-for-byte (`cmp -s`) against the building host. |
| GitHub upload | None from the originating Mac. Section 4 of the superseded document stays `PENDING`. Publication still requires explicit owner approval. |
| Phase 1 and 2 repeat rule | Applies per host: run Stage 1 and Stage 2 **once** on the remote Mac, then never repeat them there. Resume later stages from that admitted Stage 2. |
| Source SHA | Use current `origin/release/1.0.0` head (it contains every fix from the superseded document section 1 plus later landings). Record the exact SHA in every receipt. |

---

## 3. Known Performance Bugs Behind the Timeout (Fix Before or Budget For)

Observed slowest batches on the originating Mac: `compiler.backend.interpreter` 172 min, `optional_record_owner` 119 min, `interpreter_compare` 76.5 min, `typed_slots_v1` 48 min; `[mir-slow] resident_default_global_owner` 40 min. One worker sat about 9h52m on `compiler.backend.interpreter_expr`.

| # | Hotspot | Location | Fix direction |
|---|---|---|---|
| P1 | O(N^2) unindexed escape scan: 19 call sites of `rsf_escape_scan_v1` rescan a HIR block (usually the whole function body) per candidate | `src/compiler/50.mir/_MirLowering/returned_struct_free_structs_v1.spl` (7), `returned_struct_free_objects_v1.spl` (3), `returned_struct_free_arrays_v1.spl` (3), `function_lowering.spl` (2), `returned_struct_loop_copy_v1.spl` (2), `returned_struct_free_m6_v1.spl` (2); 3 sites scan a loop body, not the whole function | Build one `RsfBodyIndexV1` per function and call the existing indexed `rsf_ix_escape_scan_v1` (`returned_struct_free_v1.spl:794`) |
| P2 | Uncached environment lookup in the LLVM operand hot path (about 11% CPU in `__findenv_locked`) | `MirToLlvm` operand translation (`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`, `class_def.spl`, `aggregate_intrinsics.spl`) | Read the env flag once per module translation and keep it in a field |
| P3 | `spl_free_batch_v1` does work even when there is nothing to free | C runtime `src/runtime/runtime_memory.c` / `runtime_native.c` | Early return when `rt_struct_alloc_len == 0` |
| P4 | Serial IR emission inside a file worker | codegen pool | Lower priority; measure after P1 to P3 |

Each fix needs a focused unit spec, Carbon review (`VERDICT: PASS`), and a green `Code Idiom & Structural Ratchet Gates` check before landing on `release/1.0.0`. Filing these as tracked bugs (tracking v2 side tables, honest `unknown` effort) is recommended.

---

## 4. Wave 1 Runbook for the Remote Mac

> Global rules from the superseded document section 6 apply: prefix `git`/`gh` with `env -u GITHUB_TOKEN -u GH_TOKEN`; no `.py`, no `curl`/`wget`; `file -> obj` only (never phased HIR/MIR/OBJ); at most one heavy compiler build at a time; no literal at-sign characters in commits, PRs, or SDN notes.

```sh
# 0. Frozen worktree at the current release head (never build in the main checkout)
env -u GITHUB_TOKEN -u GH_TOKEN git fetch origin release/1.0.0
SRC_SHA=$(env -u GITHUB_TOKEN -u GH_TOKEN git rev-parse origin/release/1.0.0)
git worktree add --detach "$HOME/work/rel100-remote-wave1" "$SRC_SHA"
cd "$HOME/work/rel100-remote-wave1"
export MACOSX_DEPLOYMENT_TARGET=15.0
export SDKROOT="$(xcrun --sdk macosx --show-sdk-path)"
export PATH="/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin:$PATH"
OUT="$PWD/build/bootstrap-rel100"

# 1. Stage 1 + Stage 2 ONCE on this host, with the Stage 2 compiler-test matrix DEFERRED.
#    Produces $OUT/stage3/aarch64-apple-darwin/stage2-admitted/simple, admission.env, and
#    $OUT/stage2-compiler-tests/aarch64-apple-darwin/deferred.env. Never edit protected bootstrap scripts.
caffeinate -is sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --full-bootstrap \
  --stop-after-stage2 \
  --defer-stage2-compiler-tests \
  --mode=dynload \
  --backend=llvm \
  --jobs=half \
  --output="$OUT"

# 2. Stage 2 admission with timeouts sized for the measured throughput.
#    On 24 GB hosts keep the caps below; on 32 GB or larger hosts the memory admission may allow more workers.
rm -rf "$OUT"/rust-cargo-target-*
env \
  SIMPLE_BOOTSTRAP_LIVE_TREE=1 \
  SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=16777216 \
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=14680064 \
  SIMPLE_BUILD_MEMORY_RESERVE_BYTES=2147483648 \
  BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT=100800 \
  BOOTSTRAP_VERIFY_TIMEOUT_SECONDS=108000 \
  BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=172800 \
  BOOTSTRAP_VERIFY_BUILD_THREADS=4 \
  BOOTSTRAP_VERIFY_TEST_WORKERS=2 \
  caffeinate -is sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs \
    --source-root="$PWD" \
    --output="$OUT" \
    --platform=aarch64-apple-darwin \
    --backend=llvm
```

Timeout sizing: on the originating 24 GB M4 the CLI build reached about 80% in 17h, so a full build is estimated at about 21 to 23h plus 1 to 2h of test rows. The values above (28h native, 30h row) leave margin. If the section 3 fixes land first, the expected time drops substantially; keep the generous timeouts for the first run anyway.

Monitoring (check errors FIRST, every few hours, never re-run passing checks):
```sh
V="$OUT/stage2-compiler-tests/aarch64-apple-darwin/verification"
grep -E '^\[ERROR\]|status=CRASH|status=TIMEOUT|failed=[1-9]' "$V/logs/compiler_cli_build.log" | tail -5
tail -3 "$V/logs/compiler_cli_build.log"
tail -15 "$OUT/logs/aarch64-apple-darwin/stage2-compiler-tests.log"
```
Pass signal: the admission script exits 0 and the verifier reports PASS rows for all four rows listed in section 1.

---

## 5. Wave 1 Closure (after admission exits 0)

Close `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` in one PR on `release/1.0.0`:
1. Flip `rcpt_mac_stage2_cli_build_timeout_20261223` from `fail` to `stale`.
2. Add a passing acceptance receipt for `criterion_id=crit_live_24gb_macos_stage2_compiler_cli_build` with the remote source SHA, `environment_id` for the remote host, `executed_count > 0`, and `evidence_ref` pointing at the admission summary (`summary.env`) contents. Record host RAM and the timeouts used (`native-internal=100800 row=108000 campaign=172800`) in the receipt note. The criterion is `specific_env` (24 GB macOS): if the remote host is not a 24 GB Mac, do **not** close globally; keep the bug `verification_pending` and add a note or blocker stating the 24 GB condition is still unreproduced.
3. Only if the host is a 24 GB Mac (otherwise skip steps 3, 3a and 4 and keep `verification_pending`): remove the `blk_stage2_matrix_rerun` blocker row (its `resume_condition` cites the old 57600/61200/172800 limits; the closing receipt supersedes it).
3a. Only if the host is a 24 GB Mac: set the bug status in `bugs_active` from `verification_pending` to `fixed` (or `verified`) and update `updated_at`.
4. Only if the host is a 24 GB Mac: add `close_evidence reproducer=test/01_unit/app/cli/worker_hir_owner_v1_spec.spl prevention=test/01_unit/app/cli/hir_worker_deadline_exit_code_spec.spl`.
5. The bug has only an SDN shard (`doc/08_tracking/bug/db/stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16.sdn`); no `.md` companion exists, so no `Status:` sync is needed unless one is added.
6. Follow every step of the superseded document section 7 (reseal, `check-bug-close-evidence.shs`, `check-bug-status-consistency.shs`, `direct-env-runtime-guard.shs --staged`, `build-carbon-libs.shs --check-versions --base origin/release/1.0.0`, Carbon review, required gate green, `gh pr merge --admin --merge`, delete the remote branch).

Then continue directly with Wave 2 from the superseded document section 6, using this host's admitted Stage 2 as `STAGE2_OUT_DIR` (same host, so the `cmp -s` provenance checks hold).

---

## 6. Originating Mac Final State

- No build or test processes running. No timers.
- Frozen worktree `/Users/ormastes/work/rel100-web-2d-layering` kept at `9c0942db532b` for log forensics only; do not resume from it on another host.
- Evidence logs: `build/bootstrap-rel100/logs/aarch64-apple-darwin/stage2-compiler-tests.log` and `build/bootstrap-rel100/stage2-compiler-tests/aarch64-apple-darwin/verification/logs/compiler_cli_build.log` in that worktree.
- No GitHub release, prerelease, tag, or binary asset was created.
