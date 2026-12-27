# macOS / Metal M4 Mac Continuation Handover (`release/1.0.0`, 2026-12-27 10:40 KST)

This handover note captures the graceful stop state of the M4 Mac `release/1.0.0` macOS/Metal session so work can resume immediately from the preserved Stage 2 admission and warm object cache — **without rebuilding Stage 2**.

For background on the earlier `00:08 KST` Mac Studio snapshot and pre-existing PR list (`#20973`..`#21186`, `ormastes/simple-os#332`), see [`macos_metal_studio_handover_2026-12-27.md`](macos_metal_studio_handover_2026-12-27.md).

---

## 1. Snapshot at Graceful Stop (`2026-12-27 10:42 KST`)

- **Target branch:** `release/1.0.0` (never target `main` for this lane).
- **Anchor commit:** `e657b84a0b9d5723846109962c1384dc5d0a09a9` (`origin/release/1.0.0`, includes PR `#21409` `cbc3e112d09`).
- **Session shutdown state:**
  - All background tasks stopped (`0` running: cancelled `task-1757` `admit-built-stage2-compiler-tests.shs`, `task-1739` `caffeinate -is`, and `task-1773` health timer).
  - All 3 subagents killed (`0` active: `disk_cleanup`, `build_perf_opt`, `carbon_perf_reviewer`).
  - Stale `verification.pgid.81299` removed after verifying PGID `82823` was gone.
  - Zero lingering `out-rel100` verifier processes (`NO_LINGERING_PROCS`).
  - Host disk free: **`47 GiB`** avail on `/`.
- **Old Dec 25 P4b live shells (`PID 88489` / `PID 97124` on `12945e27a9b4`):**
  - Completed ~`06:45 KST` (built 11/11 slim binaries, minos `15.0`, 64 MiB stack, 0 Homebrew dylibs, 8/8 `check-slim-core-acceptance.shs` PASS).
  - **Rejected for RC:** Phase 7 aborted in `2m16s` with `SIGSEGV` at `0x0` in `MirLowering.optional_inner_eq_type_v1` (already fixed on `release/1.0.0` via `f096d7717c7`/`0b44fa64f47`/`4285b574973` + `#20590`; `core06_passive_sdn` `/src/src/` bug also fixed).
  - Failed `p7-internal-linker` (`4.2G` CoW) and `logs/p7.log` were already removed by cleanup.
- **Tracking DB state (synced via PR `#21409`, `cbc3e112d09`, commit `ad9c3c9796e`):**
  - **0 open / in-progress** Mac/Metal bugs or todos.
  - **13 Mac/Metal bugs + 11 Mac/Metal todos** all cleanly `verification_pending` with `2026-12-27` investigation logs and preserved blocker rows (down from 14 bugs after Mac Studio PRs `#21333` and `#21334`).
  - Note: 12 of the 13 bug shards use table `bugs_active |...|`; only `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23.sdn` uses `bugs |...|`.

---

## 2. Merged Work Since `00:08 KST` Handover

### 10 Build Perf / Memory / Storage Optimization PRs (All Independent `Gemini Carbon (High)` `VERDICT: PASS`)
1. **`#21351` (`581e819a88e`):** CoW `file_clone_extents` (`clonefile` with `CLONE_NOFOLLOW`) for Darwin link snapshots + canonical `protected_archive` + ABI registration.
2. **`#21361` (`f06e0c2fa33`):** Gate verbose `phase2:surface:file:*` logs behind `driver_phase_trace_enabled()`.
3. **`#21366` (`f280d5c918d`):** Explicit `-> ()` on 29 void fns across 10 modules (`-436` fallbacks) + zero-import `module_tldr_sections_v1.spl`.
4. **`#21373` (`12af345b3c4`):** Explicit `-> ()` on 23 void fns batch 2 (`-741` cumulative).
5. **`#21378` (`3910459cb1c`):** CRLF-fast-path line split + UTF-8-safe byte-offset `stable_id.spl` (`-47.5%` exec, `-26.1%` instructions, `-822 MiB` peak).
6. **`#21381` (`625062e9b0e`):** Explicit `-> ()` on 31 void fns batch 3 (`-984` cumulative across 30 modules).
7. **`#21384` (`3851638098f`):** Paren depth tracking in multiline `use`/`import`/`export`.
8. **`#21386` (`3e057170f0d`):** Shared byte-scanned `module_tldr_is_impl_decl_v1` for single-line generic `impl<...>`.
9. **`#21390` (`6dcf1c8062d`):** Byte-scanned `_tldr_scan_attr_line_v1` + `_tldr_split_cfg_attrs_v1` for multiline attribute lines.
10. **`#21397` (`61ee0ca5216`):** Shared byte-scanned `module_tldr_fn_header_unbalanced_v1` + multiline `generic|` continuation & `missing-generic-body` backstop + `sig_code` comment stripping.

### Other Merged & Parked Items
- **Tracking DB Sync PR:** `#21409` (`cbc3e112d09`, 13 Mac/Metal bug shards + `todo_db.sdn` synced & resealed, 18/18 push gates PASS).
- **Mac Studio PRs:** `#21333` and `#21334`.
- **Parked Track 2B patch (needs explicit user approval for `allow-protected-bootstrap-change` on protected bootstrap scripts):**
  - `/Users/ormastes/.gemini/antigravity-cli/brain/21d1c251-1d2b-40d0-b28c-6eaba22c0f9a/scratch/track2b_protected_bootstrap_hir_seed.patch` (`-3.03 GiB` / `-2,890` dead `.hir` files).
  - Do NOT bypass `check-protected-bootstrap-user-permission.shs`.

---

## 3. Preserved Ready-to-Resume Artifacts (`/Users/ormastes/work/rc-next/out-rel100`) — Do NOT Rebuild Stage 2

- **Source checkout:** `/Users/ormastes/work/rc-next/repo` (at `61ee0ca5216`) + pinned source root:
  `/Users/ormastes/work/rc-next/repo/build/bootstrap/pinned-src/pinned-61ee0ca5216f`
- **Admitted Stage 2 binary** (built in ~34m at 8 threads, `1,999` rebuilt modules, sanity `PASS - 7 of 7`, struct receiver/runtime capability `PASS`):
  - `/Users/ormastes/work/rc-next/out-rel100/stage2/aarch64-apple-darwin/simple` (`250M`, `Simple v1.0.0-rc.1`, `nm -gU` `rt_file_clone_extents=1`).
  - Note: `LC_BUILD_VERSION` `minos 26.0` and `/opt/homebrew/opt/zstd/lib/libzstd.1.dylib` are **expected** on the unshipped Stage 2 bootstrap compiler per `~/.simple/bootstrap/rc15-20261224/keep/rc/plan.md` lines 12–14. Strict `minos <= 15.0` and zero Homebrew dylibs apply to the slim runtime archives (`libsimple_runtime.a`, `libsimple_compiler_backfill.a`) and Phase 4 / Phase 7 deliverables.
  - `/Users/ormastes/work/rc-next/out-rel100/stage3/aarch64-apple-darwin/stage2-admitted/simple` (`sha256=042290b21e61a92f1a1e449a4d2cefffcc6236ebc6a733d2a5bbfd0700d5d106`) + `admission.env` + `runtime-capsule.env`.
  - `/Users/ormastes/work/rc-next/out-rel100/stage3-planner-admission.receipt`.
  - Warm Rust target cache preserved (`rust-cargo-target-c50f66e24c7b`, `0s` rebuild skip).
- **Warm Stage 2 compiler-test object cache preserved:**
  - `/Users/ormastes/work/rc-next/out-rel100/stage2-compiler-tests/aarch64-apple-darwin/cache/compiler-tools/stage2/` (**`613` `.o` files** already compiled across `full-cli` + `test-runner`, `unit-dispatch total=4588 tldr=4495 (98.0%)`, zero crashes).
  - Prior `rejection.env` (from `task-1550`'s sleep-affected timeout) was already archived to `rejection.env.superseded-20261227T013114Z` when `task-1757` started.

---

## 4. Exact Copy-Paste Resume Sequence (With Sleep & Timeout Fixes)

### Two Critical Lessons Learned This Session
1. **Always run under `caffeinate -is`.** macOS idle-slept for ~60 minutes (`09:25 -> 10:24 KST`), burning 3,600s of wall clock and causing the first `compiler_cli_build` timeout (`status=124`, `elapsed_seconds=6813`, `max_rss_kib=6779152`).
2. **Explicitly override verification timeouts when passing explicit RSS cap + threads.** Passing `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=18874368` + `BOOTSTRAP_VERIFY_BUILD_THREADS=6` produced `scale=x1` (`row=4500s`, `native-internal=3600s`, `campaign=7200s`), whereas 24 GiB Darwin hosts normally scale to `18000s`/`14400s`. Always pass `--timeout-seconds=21600`, `BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT=18000`, and `BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=28800`.

### Phase 1 (~1.5–3.0 h): Resume Stage 2 Admission on Warm Cache
```sh
cd /Users/ormastes/work/rc-next/repo && \
export MACOSX_DEPLOYMENT_TARGET=15.0 && \
export SDKROOT="$(xcrun --sdk macosx --show-sdk-path)" && \
export SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=18874368 && \
export SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=16777216 && \
export SIMPLE_BUILD_MEMORY_RESERVE_BYTES=1073741824 && \
export BOOTSTRAP_VERIFY_BUILD_THREADS=6 && \
export BOOTSTRAP_VERIFY_TEST_WORKERS=4 && \
export BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT=18000 && \
export BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=28800 && \
caffeinate -is sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs \
  --source-root=/Users/ormastes/work/rc-next/repo/build/bootstrap/pinned-src/pinned-61ee0ca5216f \
  --output=/Users/ormastes/work/rc-next/out-rel100 \
  --platform=aarch64-apple-darwin \
  --backend=llvm \
  --strategy=normal \
  --timeout-seconds=21600 \
  > /Users/ormastes/work/rc-next/logs/admit-s2-rel100.log 2>&1
```
- Monitor `/Users/ormastes/work/rc-next/out-rel100/logs/aarch64-apple-darwin/stage2-compiler-tests.log` and `verification/summary.env`.
- On PASS (`stage2-compiler-tests.env` published), close `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` + `todo 1493` using `$Q/keep/close/stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16.pl` (where `Q=$HOME/.simple/bootstrap/rc15-20261224`), reseal SDN files, run tracking gates, and land DB PR on `release/1.0.0`.

### Phase 2 (~2.5–4.0 h): Stage 3 Self-Host + Phase C Closeouts
Run Stage 3 with **`--jobs=1`** and **`SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB` unset** (required to test default cap for `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13`):
```sh
cd /Users/ormastes/work/rc-next/repo && \
export MACOSX_DEPLOYMENT_TARGET=15.0 && \
export SDKROOT="$(xcrun --sdk macosx --show-sdk-path)" && \
unset SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB && \
caffeinate -is sh scripts/bootstrap/bootstrap-from-scratch.sh \
  --resume-stage3-from-admitted=/Users/ormastes/work/rc-next/out-rel100 \
  --bootstrap-receipt=/Users/ormastes/work/rc-next/out-rel100/stage3-planner-admission.receipt \
  --backend=llvm \
  --win-config=mingw \
  --jobs=1 \
  > /Users/ormastes/work/rc-next/logs/s3-rel100.log 2>&1
```
Phase C closeouts (`$Q/keep/close/*.pl`):
- `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05.pl` (P3)
- `stage3_macos_full_graph_hir_sigsegv_2026_09_21.pl` (P0)
- `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31.pl` + `todo 868` (P3/P2 — run `SIMPLE_MIR_TAG_PROBE=1` N=10, `ROUTE_REPAIR=approved`)
- `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13.pl` (P2)
- `stage3_current_source_hir_rss_termination_2026_08_14.pl` (P0 — capture `SIMPLE_MEM_SNAPSHOT_FILE`)
- `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06.pl` (P3)
- `todo_325.pl` (P3 — `build-macos-gpu-2d-live-native.shs --build metal` / `--verify metal` + `check-metal-generated-2d-readback.shs` + `processing_metal_msl_backend_spec`)

### Phase 3 (~3.0–5.0 h): Runtime Artifacts Refresh, Phase 4 (`4–6` threads), Phase 7 Internal Linker & Verification Lanes
1. Refresh `$RC_ROOT/runtime-artifacts-top` from `/Users/ormastes/work/rc-next/out-rel100/stage3/aarch64-apple-darwin/stage2-runtime-authority`: copy **ONLY** `libsimple_runtime.a` and `libsimple_compiler_backfill.a` (**NEVER** copy `libsimple_native_all.a` — Homebrew LLVM objects are minos `26.0`). Verify:
   ```sh
   sh "$RC_ROOT/check-minos.shs" --min 15.0 --at-most "$RC_ROOT/runtime-artifacts-top"
   ```
2. Run `phase4.shs` (`--composition=core-host-slim --p4-stage5-tools=all --jobs=4..6`) with:
   `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=18874368`, `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=16777216`, `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=1073741824`.
3. Run `phase7.shs` (`SIMPLE_LINKER=internal`) -> `promote-p7.shs` -> `check-minos.shs`, `check-stacksize.shs`, `check-xray.shs` (strict `15.0` on shipped executables, zero Homebrew dylibs).
4. Run sequential verification lanes: V1 (GPU), V2 (link/MCP), V3 (check/audit), `run-sharded-specs.shs`, and `run-4cell-and-perf.shs` (always inspect `results.txt`).

### Phase 4 (~1.0–1.5 h): Phase B Live Checks, RC Qualify/Publish (Pre-Approved) & Phase A Closeouts
- **Phase B** (build `libspl_winit.dylib` after heavy builds finish):
  - `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06.pl` (P2 — `check-wm-retained-web2d-perf-evidence.shs --capture-retained-perf-receipt`)
  - `gui_winit_window_not_registered_window_server_2026-07-06_non_es.pl` + `todo 1337` (P2 — `check-macos-gui-live-window-evidence.shs` + `macos_window_registration_spec`, `REG_STRICT_EVIDENCE=0`)
  - `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26.pl` (P2 — Vulkan probe + 2 guard specs built by Stage 4 CLI, MoltenVK)
  - `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30.pl` (P2 — Stage 4 `test test/02_integration/app/test_runner_native_backend_spec.spl --mode=interpreter`)
  - `todo_1330.pl` (P3 — 30-sample Stage 4 CLI startup & `otool -l` load commands)
  - `todo_1323.pl` (P2 — native 8K `draw_ir_damage_8k_bench.spl`)
- **RC Publish (pre-approved once all `keep/rc/plan.md` gates pass; does NOT cover SDK or `simply`):**
  - `qualify-and-stage-rc.shs` -> `stage-extra-rc-assets.shs` -> `check-packages.shs` -> `ci-probes.shs` -> `publish-and-verify-gh-rc.shs`.
  - Watch auto-dispatched `macos-arm64-p4-ci.yml` until `"macos-arm64 P4a debug+xray"` executes green (not skipped) and `platform-wide-tools-rc.yml` darwin-arm64 tools shard passes.
- **Phase A closeouts:**
  - `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23.pl` (P1)
  - `todo_960.pl` (P1)
  - `todo_1103.pl` (P1)

### Phase D — Externally / Policy / Budget-Blocked Items (Report Honestly, Do Not Fabricate Closes)
- `macos_full_cli_gui_admission_process_proof_2026-07-27` (P3) + `todo 1347` (P3): Apple Developer signing identity and Endpoint Security entitlement required.
- `todo 342` (P2): Hard-blocked on shared gate `todo 341` being closed.
- `todo 320` (P0): Requires Stage 3 `--jobs=8` peak RSS `< 1,000,000,000` bytes.

---

## 5. Hard Protections, Pitfalls & PR / Tracking Gates

### Protected Paths & PIDs
- **NEVER touch `/Users/ormastes/simple` working tree** (detached with unrelated staged files from another session) and **NEVER run `git gc` or `git prune`** in `/Users/ormastes/simple` (`/Users/ormastes/work/rc-next/repo` is a `--shared` clone; only `git worktree remove` / `prune` allowed).
- **NEVER write to or delete `/Users/ormastes/.simple/bootstrap/rc15-20261224/**`** without explicit user permission (read-only reference only).
- Other protected paths/PIDs: `/Users/ormastes/work/mac_rc/**`, `/Users/ormastes/simple/build/bootstrap/mcp-package/**`, `/private/tmp/simple-bin-fp-v1`, `/private/tmp/kill_simple_monitor.*` (`PID 2884`), `/private/tmp/mac-closeout-wt`, `/private/tmp/claude-501/s/772530163639/scratchpad/wt-metal-plan` (`PID 79412`), `/private/tmp/claude-501/s/873177001534/scratchpad/{wt-os,os-out}` (`PID 99129`/`99301`), live MCP PIDs.
- Clean worktree for docs/DB/code PRs: `/Users/ormastes/.simple/worktrees/rel100-goal/build-perf-opt`.
- Do NOT skip `file_hash_sha256_or_shell` on `aot-<hash>.o` (filenames hash `(cache_scope, module_name)`, not content digest).
- Do NOT use `file_hardlink` on unsealed link inputs (use CoW `file_clone_extents`).
- Never run `deploy-local-release-bins.shs`.
- Mandatory independent `Gemini Carbon (High)` review (`VERDICT: PASS`) -> land on `origin/release/1.0.0` (`ormastes/simple-os` first if `src/os/**`) -> verify -> close for every code fix.

### SDN Reseal & Tracking Verification Gates
After editing any bug shard (`doc/08_tracking/bug/db/*.sdn`) or `doc/08_tracking/todo/todo_db.sdn`:
```sh
sh scripts/check/reseal-sdn-crc32.shs <changed.sdn>
sh scripts/check/check-sdn-crc32-sealed.shs --range origin/release/1.0.0..HEAD
sh scripts/check/check-sdn-crc32-sealed.shs --presence
sh scripts/check/check-sdn-row-shape.shs --range origin/release/1.0.0..HEAD
sh scripts/check/check-todo-seal-sidecar-count.shs --rev HEAD
sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD
sh scripts/check/check-tracking-db-unique-ids.shs
```
Note: `check-sdn-row-shape.shs` without `--range` reports pre-existing unrelated rows in `bug_db.sdn` and `todo_db.sdn` line 8412 (`orphan row 1402`). Always use `--range origin/release/1.0.0..HEAD` and `--rev HEAD`.

### Push / PR / Merge Protocol
- **Zero literal at-sign characters** in commit messages, PR titles/bodies/comments, or new SDN notes on `ormastes/simple`.
- In zsh, brace `"${SHA}:refs/heads/${BRANCH}"`.
```sh
env -u GITHUB_TOKEN -u GH_TOKEN MUST_CHECK_PUSH_BUDGET_S=120 git -c http.version=HTTP/1.1 push origin "${SHA}:refs/heads/${BRANCH}"
env -u GITHUB_TOKEN -u GH_TOKEN gh pr create --repo ormastes/simple --base release/1.0.0 --head "$BRANCH" --title "..." --body "..."
env -u GITHUB_TOKEN -u GH_TOKEN gh pr diff <n> --name-only
env -u GITHUB_TOKEN -u GH_TOKEN gh pr review <n> --comment -b "..."
env -u GITHUB_TOKEN -u GH_TOKEN gh pr view <n> --comments
env -u GITHUB_TOKEN -u GH_TOKEN gh pr merge <n> --admin --merge --match-head-commit "$SHA"
env -u GITHUB_TOKEN -u GH_TOKEN git -c http.version=HTTP/1.1 push origin --delete "$BRANCH"
```
