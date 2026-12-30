# macOS Wave 1 Verification & Honest Audit Receipt (2026-12-27)

## 1. Host, Worktree, and Admitted Stage-2 Producer Identity

- **Host:** Apple M4 (`aarch64-apple-darwin`, `Darwin 25.5.0 arm64`, `macOS 26.5 (25F71)`, `24 GiB` RAM)
- **Darwin SDK / Toolchain:**
  - `SDKROOT=/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX26.2.sdk`
  - `MACOSX_DEPLOYMENT_TARGET=26.2`
  - `PATH` prepended with Homebrew LLVM `23.1.1_1` (`/opt/homebrew/Cellar/llvm/23.1.1_1/bin`)
- **Worktree & Source SHA:** `/Users/ormastes/work/rel100-default-nogc-async-mut` on branch `work/rel100-close-macos-bug-and-todos` at commit `f6ed6be52b359b569dbb31f36968c4401ed6ca28`
- **Admitted Pure-Simple Stage-2 Producer (READ-ONLY):**
  - Binary: `/Users/ormastes/work/rc-next/out-rel100/stage2/aarch64-apple-darwin/simple`
  - `candidate_sha256`: `042290b21e61a92f1a1e449a4d2cefffcc6236ebc6a733d2a5bbfd0700d5d106`
  - Pinned Stage-2 build source: `/Users/ormastes/work/rc-next/repo/build/bootstrap/pinned-src/pinned-61ee0ca5216f` (`61ee0ca5216f6a3492657beba85ed48a27494d6f`)
  - Runtime authority: `/Users/ormastes/work/rc-next/out-rel100/stage3/aarch64-apple-darwin/stage2-runtime-authority` (`runtime_snapshot_sha256=07dc1b1cf628f230d2f5ae3865b509fd3f7f1e295acf76af35b7b3fc4da53193`)
  - Canonical admission replay: `SCV_PROFILE_COMPILER=/Users/ormastes/work/rc-next/out-rel100/stage2/aarch64-apple-darwin/simple sh scripts/check/check-scv-inventory-resource-profile.shs --admission-only` -> `admission_validated=yes`, `PASS — Stage 2 admission verified for SCV resource profile` (`rc=0`)

---

## 2. TODO `#868` & Bug `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` — CLOSED (`10/10 PASS`)

### 2.1 Live `N=10` `SIMPLE_MIR_TAG_PROBE=1` Positional Stage-3-Route Probe

Executed `N=10` isolated, uncached native builds of `scripts/check/cert/redeploy_gate/fixtures/stage2_module_path_naming.spl` (`use compiler.common.module_path_naming.{module_logical_name_from_path}`) through the admitted pure-Simple Stage-2 compiler's in-process positional Stage-3 route (`--mode dynload`, `SIMPLE_BOOTSTRAP=1`, `SIMPLE_STAGE3_STREAMING_SURFACES=0`, `SIMPLE_FRONTEND_CACHE=0`, `SIMPLE_NATIVE_ARENA_DECLS=1`, `SIMPLE_NO_STUB_FALLBACK=1`, `SIMPLE_BOOTSTRAP_STAGE3_REQUESTED_ROUTE=direct`, `SIMPLE_BOOTSTRAP_STAGE3_FALLBACK_ROUTE=none`, `SIMPLE_MIR_TAG_PROBE=1`), with fresh per-run `HOME`, `TMPDIR`, and `--cache-dir`:

```sh
env HOME="$RDIR/home" TMPDIR="$RDIR/tmp" \
  SDKROOT="$SDKROOT" MACOSX_DEPLOYMENT_TARGET="$MACOSX_DEPLOYMENT_TARGET" \
  SIMPLE_BINARY="$STAGE2" SIMPLE_LIB="$WT/src" \
  SIMPLE_BOOTSTRAP=1 SIMPLE_NO_DEPRECATED_WARNINGS=1 \
  SIMPLE_STAGE3_STREAMING_SURFACES=0 SIMPLE_FRONTEND_CACHE=0 \
  SIMPLE_NATIVE_ARENA_DECLS=1 SIMPLE_NO_STUB_FALLBACK=1 \
  SIMPLE_BOOTSTRAP_STAGE3_REQUESTED_ROUTE=direct \
  SIMPLE_BOOTSTRAP_STAGE3_FALLBACK_ROUTE=none \
  SIMPLE_NATIVE_BUILD_TARGET=aarch64-apple-darwin \
  SIMPLE_NATIVE_BUILD_THREADS=1 \
  SIMPLE_NATIVE_BUILD_CACHE_DIR="$RDIR/cache" \
  SIMPLE_RUNTIME_PATH="$RUNTIME_DIR" \
  SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap \
  SIMPLE_MIR_TAG_PROBE=1 \
  "$STAGE2" native-build \
    --target aarch64-apple-darwin --backend llvm \
    --runtime-bundle core-c-bootstrap --threads 1 \
    --cache-dir "$RDIR/cache" --mode dynload \
    --runtime-path "$RUNTIME_DIR" -o "$RDIR/out" \
    scripts/check/cert/redeploy_gate/fixtures/stage2_module_path_naming.spl
```

| Run | `compile_rc` | `run_rc` | `log_lines` | `hir_lowered` | `mir_done` (`2/2`) | `rebuilt` | `anomalies` (`disc=-1` / `ZeroKind` / `E-MIR-TYPE` / `mir-tag-probe`) | `real_s` | `peak_rss_bytes` | Built Binary `sha256` | Exact 3-Line Output Match |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `10.15` | `660307968` | `c3cafb5ee3716327671161bac8263f5b52effc8127138e4dc3a9e3258baf2239` | `yes` |
| 2 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.59` | `660488192` | `cab0fff459da708c529465b517d8640ec035379f8e4466eb46abb5daaa20e1bc` | `yes` |
| 3 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.25` | `653901824` | `18d66ce5d31cf17d1ea8a38aa5d63daf837c0e2654407b62215137fa997f46e6` | `yes` |
| 4 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.42` | `650936320` | `2c08a5b476b9cc72a4e02730d1e7c0c2848ab06ddfc0c146d387c23e3082c142` | `yes` |
| 5 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.35` | `661569536` | `40b313545ba245f4874f40f2359b4773e9c8cd3723e360beb079e3a5193382cd` | `yes` |
| 6 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.33` | `652197888` | `63992a2998c1ea705a88740e351e20a03f6c6b8e3c1fc927dbe0c132f224075c` | `yes` |
| 7 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.40` | `653197312` | `bad3c2cb0eaf24301bbe7c0987c3fb44f82ce4e5152499ad83cc0dbf41322736` | `yes` |
| 8 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.42` | `653000704` | `56da9c791396bd322bf615ecb39d2758c376b8508b6a3e16f0b4b137f6a7eb22` | `yes` |
| 9 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.52` | `661798912` | `07b580180107626918782ad209b9e03081ef7e2400f4e9f8e908f0bd1ec8b2c5` | `yes` |
| 10 | `0` | `0` | `75` | `2` | `1` | `2` | `0` | `9.79` | `663764992` | `135f9212b4ab9e02c61a0489377b67b14c44e47c613c13f9da6d55496565d716` | `yes` |

- **Non-vacuity verified on all 10/10 runs:**
  - `[hir-cache] adopted=0 lowered=2` (`hits=0 misses=2 stores=2`)
  - `[mir] 2/2 rss_mib=538 elapsed_s=0 module=compiler.common.module_path_naming`
  - `Cache: reused 0 modules; rebuilt 2.`
  - `SIMPLE_MIR_TAG_PROBE=1` (`src/compiler/50.mir/_MirLowering/function_lowering.spl:260,921-975`) checked `_sffi_hir_type_discriminant(fn_.params[pmi].type_.kind)` across every parameter of every lowered function and emitted `0` anomalous (`disc == -1`) records across all 10 runs.
  - Every compiled Mach-O arm64 binary exited `0` and printed exact stdout:
    ```text
    app.cli.native_build_main
    compiler.driver.driver
    app.cli.main
    ```

### 2.2 Stage-3-Mode 4,588-Module `ZeroKind=0` Verification Receipt

- Inspected read-only Stage-3-mode (`SIMPLE_BOOTSTRAP_STAGE3=1`) 4,588-module compilation log produced by the same admitted macOS arm64 Stage-2 compiler (`042290b21e61a92f1a1e449a4d2cefffcc6236ebc6a733d2a5bbfd0700d5d106`):
  - Path: `/Users/ormastes/work/rc-next/out-rel100/stage2-compiler-tests/aarch64-apple-darwin/verification/logs/compiler_cli_build.log`
  - Size / Lines: `11,810,975` bytes, `84,241` lines
  - `sha256`: `71db62ed026d437029c64d3e4865f1f019a97c920446beff722bf22d7bb34c7a`
  - Pattern check `grep -Ec "ZeroKind|disc=-1|E-MIR-TYPE|ZERO-OR-NIL-KIND"`: **`0` hits** (`ZeroKind=0`, `disc=-1=0`, `E-MIR-TYPE=0`).
- Combined with pre-staged CU-015 contract specs (`aggregate_block_copy_nil_passthrough_source_contract_spec.spl` and `zerokind_nil_optional_aggregate_invariant_spec.spl`), both **TODO `#868`** (`completed`) and **`self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31`** (`fixed`) satisfy all closure criteria on `aarch64-apple-darwin`.

---

## 3. TODO `#320` Micro SCV Resource Profile Pre-Check — Stays `verification_pending`

Ran `scripts/check/check-scv-inventory-resource-profile.shs` against admitted Stage-2 (`042290b21e61a92f1a1e449a4d2cefffcc6236ebc6a733d2a5bbfd0700d5d106`):

1. **Admission check (`--admission-only`):**
   - `admission_validated=yes`
   - `PASS — Stage 2 admission verified for SCV resource profile` (`rc=0`)
2. **Cold SCV inventory scan & apply (default `12,288 MiB` reserve):**
   - `[scv] cold-init scan start lines=68150` -> `[scv] cold-init scan done events=22056` -> `[scv] cold-apply done entries=22173`
   - Elapsed: `47.88s` (`user 20.83s`, `sys 18.83s`)
   - **`maximum resident set size`: `967,753,728` bytes** (`922.9 MiB`, `< 1,000,000,000` bytes); `peak memory footprint`: `956,106,120` bytes
   - Post-init build guard exited `3` because concurrent host build (`task-2046`) left `9,419 MiB` free RAM vs default `12,288 MiB` `SIMPLE_BUILD_MEMORY_RESERVE_BYTES`.
3. **8-module fixture compile probe (`SIMPLE_BUILD_MEMORY_RESERVE_BYTES=4294967296`):**
   - Compiling `test/fixtures/scv_inventory_memory/profile.spl` (`8` modules including `lib.nogc_sync_mut.io.*`) reached `phase=native_compile` at `elapsed_ms=59359` with **`resident_kib=2,161,888`** (`~2.11 GiB` / `2,213,773,312` bytes, above `check-scv-inventory-resource-profile.shs:208`'s strict `< 1,000,000,000` B `compile` cap) and hit the `180s` bounded timeout (`exit 124`) while 7 `llc` workers contended with `task-2046`.
4. **Honest disposition:** Kept **TODO `#320`** in `verification_pending`. Cold SCV scan+apply itself now stays below `1,000,000,000` bytes (`967,753,728` B), while full `crit_320_macos_stage3_jobs8_rss` qualification awaits an exclusive/quiet host window and Stage-3 `jobs=8` `< 1,000,000,000` B RSS verification.

---

## 4. Honest Wave 1 Audit of Remaining Active macOS Items

### 4.1 TODO `#960` (`macos-arm64-p4-ci.yml` Release Maintenance Matrix)
- Inspected GitHub Actions runs `52074695385` (`66ca30a1c00`) and `52052207443` (`620eccd2fa1`).
- Although the workflow conclusion is `success`, job `resolve darwin-arm64 RC` (`161017253789`) downloaded `rc-1.0.0-rc.88` (a Phase-1 Rust seed `.spk` built at `a46371eca5e` without `libsimple_compiler_backfill.a`), emitted `Resolved rc_tag=rc-1.0.0-rc.88 qualified=false need_p3=false run_p4=false runtime_ok=false`, and **`skipped`** `p3-bootstrap`, `p4a-debug-spy`, and `p4b-release`.
- Per Tracking v2 policy (`doc/07_guide/infra/tracking/tracking_acceptance_policy.md` §4.2), `skip` never satisfies acceptance. Stays open awaiting publication of a Phase-4 `darwin-arm64` RC (`TODO #1103`).

### 4.2 Bug `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23` (`platform-wide-tools-rc.yml`)
- Inspected `platform-wide-tools-rc.yml` run `52067756753` (`ec6f57bc9ce`) and queued run `52102575367` (`f6ed6be52b3`).
- Run `52067756753` resolved `darwin=rc-1.0.0-rc.88 (phase=1)` (Rust seed, predating pure-Simple `_c_driver_probe_v1` fixes `933469727f2` and `9c95a80c140`):
  - `[2/simple_lsp_mcp_server]` (`161004568444`, `965 KB`), `[6/simple_interpreter]`, and `[8/simple_lint]` linked cleanly via `/opt/homebrew/opt/llvm/bin/clang` and passed smoke.
  - `[1/simple_mcp_server]` (`161004568398`, `2,577 KB`) linked cleanly via `/opt/homebrew/opt/llvm/bin/clang`, then failed pre-`f04f789fe1c` JSON-RPC framing smoke.
  - `[7/spm]` (`161004568408`) failed in Rust-seed HIR (`src/app/pkg/storage.spl: cannot infer field type ... struct 'ANY' field 'receipts'`) before link.
- Because `rc.88` is Phase-1 Rust seed, pure-Simple `_c_driver_probe_v1` was not exercised in CI. Stays `verification_pending` until a Phase-4 `darwin-arm64` RC (`#1103`) executes all 8 Darwin tool matrix jobs cleanly.

### 4.3 TODO `#1493` (24 GB macOS Stage-2 `compiler_cli_build` Matrix)
- Audited read-only `/Users/ormastes/work/rc-next/out-rel100/stage2-compiler-tests/aarch64-apple-darwin/`:
  - Admitted Stage-2 (`042290b21e61a92f1a1e449a4d2cefffcc6236ebc6a733d2a5bbfd0700d5d106`, pinned `61ee0ca5216f6a3492657beba85ed48a27494d6f`) completed 4,588-module HIR/MIR/codegen up to module `613` with **0 HIR worker crashes** and **0 `ZeroKind` / `disc=-1` / `E-MIR-TYPE` errors** across `compiler_cli_build.log` (`11,810,975` B, `84,241` lines), `stage2-receiver.log`, and `stage2-sanity.env.*`.
  - Attempt 1 hit unscaled `campaign=7200s` (`status=124` at `6,813s`); Attempt 2 retains `613` cached `.o` artifacts ready for quiet-host continuation after `task-2046`. Stays open/in-progress until full matrix completion receipt is captured.

### 4.4 TODO `#1347` (Signed Endpoint Security Collector Live Admission Proof)
- Checked local macOS signing store via `security find-identity -v -p codesigning` -> `0 valid identities found`.
- Verified `config/security/macos_gui_es_collector_policy.env` remains `status=unavailable`, `signing_identity=unassigned`, `team_identifier=unassigned`.
- Recorded explicit blocker `blk_macos_es_entitlement_host` (`kind=environment`) in `doc/08_tracking/todo/todo_db.sdn`; stays `verification_pending`.

### 4.5 TODO `#342` (macOS Profile-Switchable Container Qualification)
- Verified upstream shared gate `TODO #341` remains `blocked`: `test/03_system/seven_items_pending/item07_containers_spec.spl` still contains 3 `fail("NOT_IMPLEMENTED S7-I07-AC05/AC07/AC08")` bodies and `src/app/optimize/collection_plan_cli.spl:206` emits `guard.typed_mir=original-no-attributed-site-consumer`; macOS Stage-4 CLI (`crit_342_macos_stage4_cli_feedback`) is also not yet produced.
- Recorded explicit blocker `blk_342_shared_todo_341` (`kind=dependency`, `target_ref=todo:341`) in `doc/08_tracking/todo/todo_db.sdn`; stays `verification_pending`.
