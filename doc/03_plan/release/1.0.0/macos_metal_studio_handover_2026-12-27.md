# macOS / Metal Mac Studio Continuation Handover (`release/1.0.0`, 2026-12-27)

> **Updated snapshot available (`2026-12-27 10:40 KST`):** For the latest graceful-stop M4 Mac state (10 merged build-perf PRs, PR `#21409` tracking DB sync, admitted `61ee0ca5216` Stage 2 binary, preserved `613`-`.o` warm cache, and copy-paste resume commands under `caffeinate -is`), see [`macos_metal_mac_handover_2026-12-27.md`](macos_metal_mac_handover_2026-12-27.md).

This handover document captures the complete state of macOS arm64 / Metal work on `ormastes/simple` `release/1.0.0` so verification, remaining fixes, RC qualification/publication, and bug/todo closeout can resume cleanly on a **Mac Studio**.

## 1. Snapshot at Handover (`2026-12-27T00:08+09:00`)

- **Target branch:** `release/1.0.0` (never target `main` for this lane).
- **Anchor commit:** `adb0377512e5813b13478e46f5f0a70dcb2fd3e1` (PR #21328 merged).
- **Open / in-progress Mac/Metal items remaining:** **`0` bugs, `0` todos**.
- **Remaining `verification_pending` items:**
  - **14 Mac/Metal bugs** (`13` originally `verification_pending` + `fixed_macos_minimum_versions_ignore_deployment_target_2026-12-24` moved from open after PR #20973 / #21186):
    - Phase A (RC / CI): `1`
    - Phase B (Seed/ObjC minos, Graphics, GUI, Timeout): `5`
    - Phase C (Stage 2 `out5`, Stage 3, Extra Stage 3): `7`
    - Phase D (Externally / Policy-Blocked): `1`
  - **11 Mac/Metal todos:**
    - Phase A (RC / CI): `2`
    - Phase B (Non-ES Aqua GUI, Full CLI Startup, Cross-OS GPU): `3`
    - Phase C (Stage 2 `out5`, Stage 3 Tag Probe, Metal MSL Readback): `3`
    - Phase D (Externally / Policy / Budget-Blocked): `3`
- **Live M4 Mac build state at handover (DO NOT disturb if still running):**
  - Build root: `~/.simple/bootstrap/rc15-20261224` (build commit `12945e27a9b46be9d33abb3dc4a6a876fd76c4fa`, merged via #20724).
  - Live shell 1: `PID 88489` -> `p4-loop.shs` -> `p4.shs` -> `phase4.shs --phase=p4b`.
  - Live shell 2: `PID 97124` -> `watch.shs rc15-20261224/p4-loop.shs ~/.simple/bootstrap/rc15-20261224/p4/logs`.
  - Published binaries so far under `p4/p4-from-p3b/bin/`:
    - `simple-debug` (`110M`, Dec 26 05:40) — `check-minos.shs` PASS (min 15.0), `check-stacksize.shs` PASS (67108864), `check-xray.shs` PASS (1 debug).
    - `simple` (`38M`, Dec 26 16:07).
  - Stage-5 tool 1 of 9 (`essentials/simple_test_runner`): actively compiling (`1,537` `.o` files in `p4/p4-from-p3b/tools-cache` at 00:11 KST, `~86%` of `1,780` modules, `p4-simple_test_runner.log` at `57M`, `0` errors in `p4.log`).
  - M4 host disk free after `disk_cleanup` Pass 1: **`71 GiB` avail** (`84%` used).

---

## 2. Mandatory Standing Directives & Repository Ratchets

### Owner Directives
1. **Land fixes before verification after Carbon review:** Every code fix must pass an **independent `Gemini Carbon (High)` review** (separate reviewer from author) and **land on `origin/release/1.0.0`** before running final verification or recording closing evidence. If touching `src/os/**`, land on `ormastes/simple-os` first and include the `Allow-Frozen-Legacy-Update: simple-os` commit trailer.
2. **Pre-approved macOS arm64 RC publishing:** Publishing the macOS arm64 RC on GitHub (`publish-and-verify-gh-rc.shs`) is pre-approved once every gate in `keep/rc/plan.md` passes (including watching auto-dispatched `macos-arm64-p4-ci.yml`). This approval does **not** cover SDK or `simply` releases.
3. **No fabricated closes:** Never close any bug or todo unless its exact canonical acceptance check actually ran and passed on landed source with durable logs and SHA-256 digests. Report externally/policy-blocked items honestly.

### Git / GitHub / Build / Tracking Rules
- Always unset stale env tokens and force HTTP/1.1 for GitHub operations:
  ```sh
  env -u GITHUB_TOKEN -u GH_TOKEN git -c http.version=HTTP/1.1 fetch --no-tags origin release/1.0.0
  env -u GITHUB_TOKEN -u GH_TOKEN MUST_CHECK_PUSH_BUDGET_S=120 git -c http.version=HTTP/1.1 push origin <sha>:refs/heads/work/<topic>
  ```
- Never push directly to `release/1.0.0` or `main`. Open a non-draft PR with `--base release/1.0.0`, inspect `gh pr diff <n> --name-only`, post `gh pr review <n> --comment`, check `gh pr view <n> --comments`, merge via `gh pr merge <n> --admin --merge --match-head-commit <sha>`, delete the remote branch, and remove the temporary worktree.
- Never put `@` characters in commit messages or PR bodies on `ormastes/simple`.
- Default build mode is `file -> obj` via `simple_build_runner`. Do **not** use `--build-mode=phased`, `--compile-mode=shard`, `--parse-sharding`, `SIMPLE_FILE_WORKERS=0`, or `SIMPLE_HIR/MIR_SHARDING=1` unless diagnosing a phased-only bug with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.
- Never run `deploy-local-release-bins.shs` (it overwrites binaries in the main checkout).
- Never edit frozen `doc/08_tracking/bug/bug_db.sdn`; edit only per-bug shards under `doc/08_tracking/bug/db/*.sdn` (which use table name `bugs` or `bugs_active`) and `doc/08_tracking/todo/todo_db.sdn`.
- `tracking_work_kind_parse` rejects `bug_fix` — use `implementation` or `mixed`.
- `check-bug-close-evidence.shs` requires distinct existing relative `_spec.spl` paths for `reproducer=` and `prevention=`.
- Tracked `.py` edits require updating exact SHA-256 pins in `scripts/check/repo_hygiene_forbidden_extensions_baseline.txt` and passing `sh scripts/check/check-repo-hygiene.shs`.
- New `pub fn` with bare primitives requires an `@allow(primitive_api) # reason: ...` annotation.
- Never touch `/Users/ormastes/simple` working tree on the M4 Mac, and never run `git gc` or `git prune` there (`~/work/rc-next/repo` is a `--shared` clone borrowing its objects; only `git worktree remove` and `git worktree prune` are allowed).
- Temporary worktrees belong under `~/.simple/worktrees/rel100-goal/<lane>` (not `/private/tmp`, which macOS clears at midnight).

---

## 3. Completed & Merged Work (13 PRs + 20 Close Scripts Ready)

| Item / Lane | Severity | Final State | Merged PRs & SHAs | Notes |
|---|---|---|---|---|
| `engine2d_cuda_metal_font_specs_fail_2026-12-24` | P3 | **`closed`** | #20974 (`99130cca992`), #20979 (`f0d36ba559a`) | 31/31 CUDA, 9/9 Metal, 6/6 retirement regression |
| `seed_stamp_omits_macos_deployment_target_2026-12-24` | P2 | **`closed`** | #20976 (`f4d7bb7d1ac`), #20986 (`ce15765a808`) | 8/8 shell, 1/1 repro spec, 2/2 prevention spec |
| `macos_deployment_target_parsers_disagree_2026-12-24` | P3 | **`closed`** | #20982 (`f0d44b40e08`), #20988 (`d00859201ef`) | 11/11 + 7/7 on landed SHA (`compiler_codegen` `2.77.0`) |
| `fixed_macos_minimum_versions_ignore_deployment_target_2026-12-24` | P3 | `verification_pending` | #20973 (`4056601cd6c`), follow-up #21186 (`423d3bd8b2f`) | Awaits seed + runtime ObjC rebuild and `otool -l` minos 15.0/11.0 |
| Lane 2E (`check-macos-gui-live-window-evidence.shs` + `todo_db.sdn` blank line) | — | **Landed** | #20992 (`98e9bfd5ea9`), follow-up #21185 (`146e37e4b39`) | SMF fix + `todo_db.sdn` malformed row fixed (`1 -> 0`) |
| Lane 2C (Metal hosted WM frame timing) | — | **Landed** | `ormastes/simple-os#332` (`d644be7446e`), `ormastes/simple#21004` (`01ec75f8812`), follow-up #21184 (`a51651e0c94`) | Guarded `host_wm_evidence_frame_timing_line` + idempotent capture receipt |

All independent post-merge `Gemini Carbon (High)` review findings on #21004, #20992, and #20973 (including `repo_hygiene_forbidden_extensions_baseline.txt` SHA-256 pins) were fixed, re-reviewed (`PASS`, 0 P0/P1/P2), and merged as #21184, #21185, and #21186.

### Fail-Closed Perl Close Scripts Ready (`~/.simple/bootstrap/rc15-20261224/keep/close/`)
20 close scripts (plus shared helper `closelib.pl`) are present and aligned with current shards. The 6 marked **(new)** were authored and verified with `perl -c` + isolated dry runs on 2026-12-26:
- `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06.pl`
- `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23.pl` **(new)**
- `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06.pl` **(new)**
- `gui_winit_window_not_registered_window_server_2026-07-06.pl`
- `gui_winit_window_not_registered_window_server_2026-07-06_non_es.pl` **(new)**
- `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26.pl`
- `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30.pl`
- `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31.pl`
- `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16.pl`
- `stage3_current_source_hir_rss_termination_2026_08_14.pl`
- `stage3_macos_full_graph_hir_sigsegv_2026_09_21.pl`
- `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13.pl`
- `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05.pl`
- `todo_1103.pl` **(new)**
- `todo_1323.pl` **(new)**
- `todo_1330.pl`
- `todo_320.pl`
- `todo_325.pl`
- `todo_342.pl`
- `todo_960.pl` **(new)**

---

## 4. Mac Studio Setup (Two Paths)

### Path A: Transfer Finished Artifacts from the M4 Mac (Fastest)
Wait until the M4 Mac P4b build exits with `P4_RC=0` (verify no live `$Q/` processes remain before copying `p4/p4-from-p3b`). Never disturb live PIDs `88489`/`97124` or run `git gc`/`git prune` on the M4's `/Users/ormastes/simple`.

Copy these items to the matching paths on the Mac Studio:
```sh
# From M4 Mac (replace <studio> with your SSH target)
Q=$HOME/.simple/bootstrap/rc15-20261224
# 1. Always copy keep/ (plan, RC helper tools, env.sh, all 20 close scripts)
rsync -aP "$Q/keep/" "<studio>:$Q/keep/"
rsync -aP "$Q/s2p.shs" "$Q/s3.shs" "<studio>:$Q/"

# 2. After M4 P4b finishes with P4_RC=0: copy P4 outputs & Stage-2 runtime authority
rsync -aP "$Q/p4/p4-from-p3b/" "<studio>:$Q/p4/p4-from-p3b/"
rsync -aP "$Q/out4/stage3/aarch64-apple-darwin/stage2-runtime-authority/" \
  "<studio>:$Q/out4/stage3/aarch64-apple-darwin/stage2-runtime-authority/"

# 3. Copy the prebuilt test-input Metal dylib referenced by Lane V1 (not shipped)
rsync -aP "$HOME/work/mac_rc/" "<studio>:$HOME/work/mac_rc/"
```
Note: If the username or home path differs on the Mac Studio, update `RC_ROOT`, `SRC`, `Q`, and `HOME`-relative paths in `keep/rc/env.sh`, `s2p.shs`, and `s3.shs`. Also clone `ormastes/simple` on the Mac Studio and check out `12945e27a9b46be9d33abb3dc4a6a876fd76c4fa` at `$RC_ROOT/repo` (or run `keep/rc/plan.md` Step 1 on the Studio).

### Path B: Clean-Room Self-Contained Setup on the Mac Studio
```sh
# Prerequisites: Xcode Command Line Tools, Homebrew llvm, rustup, gh, perl, jq
xcode-select -p
brew list llvm >/dev/null || brew install llvm
env -u GITHUB_TOKEN -u GH_TOKEN gh auth setup-git

git clone -b release/1.0.0 https://github.com/ormastes/simple.git "$HOME/simple"
export MACOSX_DEPLOYMENT_TARGET=15.0
export SDKROOT="$(xcrun --sdk macosx --show-sdk-path)"
unset GITHUB_TOKEN GH_TOKEN

# Fast native compiler install for non-bootstrap checks:
cd "$HOME/simple"
sh scripts/release/deploy-gh-rc-local.shs
```
If rebuilding from scratch without transferring M4 outputs, run the full sequence from a clean worktree on `release/1.0.0`:
1. `sh scripts/bootstrap/phase2.shs --output="$Q/out5" --backend=llvm --jobs=<N> --max-rss-kib=16777216 --produce-receipt=verify-landed-compiler-fix`
2. `sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs --source-root=<src> --output="$Q/out5" --platform=aarch64-apple-darwin --backend=llvm --strategy=normal`
3. `sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted="$Q/out5" --bootstrap-receipt="$Q/out5/stage3-planner-admission.receipt" --backend=llvm --win-config=mingw --jobs=<N>`
4. `sh scripts/bootstrap/phase4.shs --backend=llvm --build-mode=file --composition=core-host-slim --needed-backends=none --no-internal-linker-gate --p4-stage5-tools=all --jobs=<N> --source-root=<src> --output="$Q/p4" --build-root="$Q/p4" --runtime-path="$Q/out5/stage3/aarch64-apple-darwin/stage2-runtime-authority" --p3b-bin="$Q/out5/stage2/aarch64-apple-darwin/simple" --non-interactive`
5. Then proceed with Phase A (`phase7.shs` onward).

### Mac Studio Resource Tuning vs Acceptance Parity
A Mac Studio has substantially more RAM and cores than the 24 GiB M4, so general builds can raise `--jobs`, `BOOTSTRAP_VERIFY_BUILD_THREADS`, `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB`, and `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB` as needed. **Preserve exact acceptance parameters for these three items:**
1. **`stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13`:** MUST run with `--jobs=1` and `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB` **unset** (the default cap is under test).
2. **`stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` / `todo 1493`:** Keep the 24 GiB cap parameters (`--max-rss-kib=16777216`, `BOOTSTRAP_VERIFY_BUILD_THREADS=3`) to preserve acceptance parity.
3. **`todo 320`:** Specifically measures Stage 3 `--jobs=8` peak RSS `< 1,000,000,000` bytes regardless of host RAM.

---

## 5. Ordered Execution Phases for All Remaining 14 Bugs + 11 Todos

### Phase A — P4b Gate, Phase 7 Internal Linker, Verification Lanes, Qualify & Publish RC
Follow `~/.simple/bootstrap/rc15-20261224/keep/rc/plan.md` strictly in order (check `df -h` >= 20 GiB before Steps 4 & 7; stop at the first failure):

1. **Step 2 — Verify P4 outputs:**
   ```sh
   source "$HOME/.simple/bootstrap/rc15-20261224/keep/rc/env.sh"
   pgrep -f "$Q/" ; grep -x PASS "$Q/p4/p4-from-p3b/p4a-sanity.status"
   ls -l "$Q/p4/p4-from-p3b/bin/simple"* "$Q/p4/p4-from-p3b/essentials"
   for c in minos stacksize xray; do sh "$RC_ROOT/check-$c.shs" "$Q/p4/p4-from-p3b/bin" "$Q/p4/p4-from-p3b/essentials"; done
   otool -L "$Q/p4/p4-from-p3b/bin/simple" | grep homebrew   # expect nothing
   for s in spl_cranelift_new_aot_module_config_v2 rt_string_from_byte_array rt_process_exists; do
     nm "$Q/p4/p4-from-p3b/bin/simple" | grep -c " [TtDdSs] _$s\$"; done   # expect 1 each
   ```
   Decision note (from `plan.md` §0): prebuilt Rust stdlib/`compiler_builtins` objects and `hosted_cocoa.o` are minos `11.0`, so `check-minos.shs --at-most "$RC_ROOT/runtime-artifacts-top"` accepts `<= 15.0` for archives while keeping executables strictly at `15.0` (never copy `libsimple_native_all.a` — Homebrew LLVM objects are `26.0`).

2. **Step 4 — Phase 7 internal Mach-O linker (`phase7.shs`):**
   ```sh
   export SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=10485760 SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=9437184 SIMPLE_BUILD_MEMORY_RESERVE_BYTES=4294967296
   mkdir -p "$RC_ROOT/logs" "$RC_ROOT/stage-p34-top"
   SIMPLE_FILE_WORKERS=1 SIMPLE_NATIVE_LIBRARY_UNITS=0 SIMPLE_LINKER=internal caffeinate -dimsu \
     sh "$RC_ROOT/repo/scripts/bootstrap/phase7.shs" --build-root="$Q/p4" --output="$RC_ROOT/stage-p34-top" \
       --source-root="$RC_ROOT/repo" --runtime-path="$A" --composition=core-host-slim \
       --no-library-units --p4-stage5-tools=all --jobs=2 > "$RC_ROOT/logs/p7.log" 2>&1
   ```
   Pass: exit `0` (not `75`, which means SKIPPED) and `stage-p34-top/p7-internal-linker/STATUS == PASS`.

3. **Step 5 — Promote stage folder:**
   ```sh
   D=$RC_ROOT/stage-p34-top/p4-from-p3b; mkdir -p "$D/bin/lib"
   cp -p "$Q/p4/p4-from-p3b/p4a-sanity.status" "$D/"
   cp -p "$Q"/p4/p4-from-p3b/bin/lib/*.dylib "$D/bin/lib/" 2>/dev/null || true
   sh "$RC_ROOT/promote-p7.shs"
   for c in minos stacksize xray; do
     sh "$RC_ROOT/check-$c.shs" "$D" "$RC_ROOT/stage-p34-top/phase3-b" "$RC_ROOT/stage-p34-top/slim-bootstrap"
   done
   ```
   Pass: `PASS - 11 programs promoted` and 3 PASS lines across 13 programs, 1 debug.

4. **Step 6 — Verification lanes (sequential):**
   ```sh
   B=$RC_ROOT/stage-p34-top/p7-internal-linker/bin/simple
   U=$RC_ROOT/stage-p34-top/p7-internal-linker/essentials/simple_test_runner
   L=$RC_ROOT/matrix-bench
   sh "$L/run-lane-v1-gpu.shs" "$B" "$U"          # [LANE V1 PASS] (uses 12-10 libspl_metal.dylib test input)
   sh "$L/run-lane-v2-link-mcp.shs" "$B" "$U"     # [LANE V2 PASS]
   sh "$L/run-lane-v3-check-audit.shs" "$B"       # [LANE V3 PASS]
   sh "$L/run-sharded-specs.shs" "$B" "$U"        # PASS: all 4 sharded spec groups succeeded
   sh "$L/run-4cell-and-perf.shs" "$B" "$U"       # ALWAYS inspect results.txt for rc!=0, BUILD_ERROR, FAIL
   ```

5. **Step 7 — Reserve tag, qualify, stage, and run CI probes on `origin/release/1.0.0` HEAD:**
   ```sh
   TAG=$(env -u GITHUB_TOKEN -u GH_TOKEN gh release list -R ormastes/simple --limit 100 --json tagName --jq '.[].tagName' \
     | sh "$RC_ROOT/repo/scripts/release/next-immutable-rc-tag.shs" --prefix rc --base-version 1.0.0)
   VER=${TAG#rc-}; echo "$TAG $VER"
   sh "$RC_ROOT/qualify-and-stage-rc.shs" "$VER"
   sh "$RC_ROOT/stage-extra-rc-assets.shs" "$VER"
   P=$RC_ROOT/rc-pkg/$VER
   sh "$RC_ROOT/check-packages.shs" "$P" "$RC_ROOT/tmp/unpacked"
   sh "$RC_ROOT/check-minos.shs" "$P"/simple-debug-spy-* "$P"/simple-release-*
   env -u GITHUB_TOKEN -u GH_TOKEN git -C "$RC_ROOT/repo" -c http.version=HTTP/1.1 fetch origin release/1.0.0
   git -C "$RC_ROOT/repo" worktree add --detach "$RC_ROOT/ci-src" FETCH_HEAD
   sh "$RC_ROOT/ci-probes.shs" "$RC_ROOT/ci-src" \
     "$RC_ROOT/tmp/unpacked/simple-$VER-darwin-arm64.tar.gz/simple-$VER-darwin-arm64" "$RC_ROOT/tmp/ci"
   ```
   Pass: final line `PASS` within the CI time budget (`2700s` total job limit).

6. **Step 8 — Publish RC (pre-approved once all gates pass) and watch CI:**
   ```sh
   env -u GITHUB_TOKEN -u GH_TOKEN git -C "$RC_ROOT/repo" -c http.version=HTTP/1.1 ls-remote --tags origin "refs/tags/$TAG"  # expect empty
   env -u GITHUB_TOKEN -u GH_TOKEN RC_PUBLISH_CONFIRM=$TAG sh "$RC_ROOT/publish-and-verify-gh-rc.shs" "$VER"
   ```
   Do **not** manually trigger a second `gh workflow run` (publish already dispatches `macos-arm64-p4-ci.yml`). Watch until green with `"macos-arm64 P4a debug+xray"` executed (not skipped).

7. **Items closed in Phase A (1 bug + 2 todos):**
   - `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23` (P1) — `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23.pl` (requires `platform-wide-tools-rc.yml` darwin-arm64 tools shard link on a published RC containing `933469727f2` and `9c95a80c140`).
   - `todo 960` (P1) — `todo_960.pl` (requires `macos-arm64-p4-ci.yml` green with `"macos-arm64 P4a debug+xray"` run, not skipped).
   - `todo 1103` (P1) — `todo_1103.pl` (requires published darwin-arm64 11-binary RC `> rc.82` + matching `macos-arm64-p4-ci` green).

### Phase B — Seed/ObjC Minos, Graphics, GUI, Timeout, Full CLI & Optional GPU (5 Bugs + 3 Todos)
First build `libspl_winit.dylib` (`sh scripts/build/build_spl_winit.shs`) and WM SFFI dylibs **after** Phase A heavy builds finish.

| Item | Sev | Verification Command / Criteria | Close Script (`keep/close/`) |
|---|---|---|---|
| `fixed_macos_minimum_versions_ignore_deployment_target_2026-12-24` | P3 | Rebuild seed + `simple-runtime` with `MACOSX_DEPLOYMENT_TARGET=15.0` vs unset (`11.0`); run `cargo test -p simple-compiler test_resolve_macos_deployment_target_and_sdk_clamp`; verify `otool -l` minos on `hosted_cocoa*.o` and seed-linked probe (fix landed in #20973 / #21186). | Shard edit + SDN gates (no `.pl` script needed) |
| `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06` | P2 | `scripts/check/check-wm-retained-web2d-perf-evidence.shs --capture-retained-perf-receipt` on live macOS hosted-WM Metal run (`>= 20` post-warmup frames, `p95 <= frame budget`, `rss <= rss budget`). | `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06.pl` |
| `gui_winit_window_not_registered_window_server_2026-07-06` + `todo 1337` | P2 | Non-ES Aqua registration in interactive desktop session (grant macOS TCC Screen Recording/Accessibility if prompted): `check-macos-gui-live-window-evidence.shs` + `macos_window_registration_spec` (`REG_STRICT_EVIDENCE=0` allowed; ES proof belongs to `todo 1347`). | `gui_winit_window_not_registered_window_server_2026-07-06_non_es.pl` |
| `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26` | P2 | Native Vulkan probe + 2 guard specs built with Stage 4 CLI + live capture. | `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26.pl` |
| `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | P2 | `<Stage 4 simple> test test/02_integration/app/test_runner_native_backend_spec.spl --mode=interpreter` completing within default 900s deadline. | `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30.pl` |
| `todo 1330` | P3 | Full-composition Phase 4 CLI: `otool -L` load commands + 30-sample `--version`/`--help` startup run. | `todo_1330.pl` |
| `todo 1323` *(cross-OS GPU)* | P2 | Native 8K (`7680x4320`, `>= 20` frames) DrawIR damage benchmark with **both** `execution=native` and `device=gpu` (fails closed on CPU-only). | `todo_1323.pl` |

### Phase C — Stage 2 (`out5` w/ Fix B) + Compiler-Test Gate + Stage 3 + Metal MSL Readback (7 Bugs + 3 Todos)
Run strictly **one heavy build at a time** (on `keep/rc/s2p.shs` / `s3.shs` adapted for `out5`):

1. **Core Stage 2 -> Gate -> Stage 3 sequence:**
   - `phase2.shs` -> `$Q/out5` (`--max-rss-kib=16777216`, `BOOTSTRAP_VERIFY_BUILD_THREADS=3` for 24 GiB parity)
   - `admit-built-stage2-compiler-tests.shs --output="$Q/out5" --platform=aarch64-apple-darwin --backend=llvm --strategy=normal`
   - `bootstrap-from-scratch.sh --resume-stage3-from-admitted="$Q/out5" --bootstrap-receipt="$Q/out5/stage3-planner-admission.receipt" --backend=llvm --win-config=mingw --jobs=<N>`

| Item | Sev | Verification Criteria | Close Script (`keep/close/`) |
|---|---|---|---|
| `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` + `todo 1493` | P1 | `compiler_cli_build` row PASS in Stage 2 compiler-test gate `summary.env` + `compiler_cli_build.log`. | `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16.pl` |
| `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05` | P3 | Stage 3 log: `0` `E-MIR-TYPE-ZeroKind`, no post-mono-verify line, `phase5:mode_dispatch` reached. | `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05.pl` |
| `stage3_macos_full_graph_hir_sigsegv_2026_09_21` | P0 | `S3_EXIT=0`, last HIR progress `HIR_DONE == HIR_TOTAL >= 848`, nil spec passing. | `stage3_macos_full_graph_hir_sigsegv_2026_09_21.pl` |
| `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` + `todo 868` | P3 / P2 | `>= 10` Stage-2 tag probe builds + Stage-3 + both contract specs + `ROUTE_REPAIR=approved`. | `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31.pl` |

2. **Extra sequential Stage 3 & Metal MSL checks:**

| Item | Sev | Verification Criteria | Close Script (`keep/close/`) |
|---|---|---|---|
| `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` | P2 | Stage 3 resume with **`--jobs=1`** and **`SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB` unset** (tests default cap). | `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13.pl` |
| `stage3_current_source_hir_rss_termination_2026_08_14` | P0 | Full Stage-3 transaction with memory snapshot file, sanity, and 2 candidate probes within RSS budget. | `stage3_current_source_hir_rss_termination_2026_08_14.pl` |
| `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` | P3 | Solo `bootstrap-from-scratch.sh --full-bootstrap --deploy` run. | `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06.pl` |
| `todo 325` | P3 | `build-macos-gpu-2d-live-native.shs --build metal` + `--verify metal` + `check-metal-generated-2d-readback.shs`. | `todo_325.pl` |

### Phase D — Externally / Policy / Budget-Blocked Items (Do Not Fabricate Closes)
- **`macos_full_cli_gui_admission_process_proof_2026-07-27` (P3) + `todo 1347` (P3):** Requires an Apple Developer signing identity and Endpoint Security entitlement (none configured on the M4 host).
- **`todo 342` (P2):** Hard-blocked on shared gate `todo 341` being `closed` (currently still open in `todo_db.sdn`).
- **`todo 320` (P0):** Requires a full Stage 3 compiler build at `--jobs=8` with peak RSS **`< 1,000,000,000` bytes** (prior recorded peak `5.41 GiB`). Measure honestly on the Mac Studio with `todo_320.pl`; if still over budget, optimize/fix and review before closing.

---

## 6. SDN Closeout, PR Landing & Post-Phase Disk Cleanup Checklist

After each close script modifies a shard or `todo_db.sdn` in an isolated worktree (`~/.simple/worktrees/rel100-goal/<lane>`):
```sh
sh scripts/check/reseal-sdn-crc32.shs <changed.sdn>
sh scripts/check/bug-db-shard.shs check
sh scripts/check/check-sdn-row-shape.shs
sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD
```
Commit, push with `env -u GITHUB_TOKEN -u GH_TOKEN MUST_CHECK_PUSH_BUDGET_S=120 git -c http.version=HTTP/1.1`, open a PR with `--base release/1.0.0`, review, merge via `--admin --merge --match-head-commit <sha>`, delete the remote branch, and remove the worktree.

### Post-Step-7 Disk Cleanup Targets (after RC Step 7 passes)
Reclaim disk safely by deleting only these derived directories:
- `$RC_ROOT/ci-src` (via `git -C "$RC_ROOT/repo" worktree remove --force "$RC_ROOT/ci-src"`)
- `$RC_ROOT/tmp/unpacked`
- `$RC_ROOT/stage-p34-top/p7-internal-linker/{cli-release,cli-debug,tools-cache}`

Keep `~/work/mac_rc` until Lane V1 finishes, and never run `git gc`/`git prune` on a repo that has active `--shared` clones borrowing its objects.
