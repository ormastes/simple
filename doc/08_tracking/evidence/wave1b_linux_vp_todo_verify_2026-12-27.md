# Wave 1B Linux/Cross-Platform `verification_pending` TODO Verification (2026-12-27)

- **Lane:** `wave1b-todo-vp-verify`
- **Host:** `linux_x86_64` (32 cores, 61 GiB RAM)
- **Target branch:** `release/1.0.0` (`959e2cf6a355ad76b41f25e94aefca69e78cbe93`)
- **Rust seed binary:** `/home/yoon/dev/simple/bin/local/simple` (SHA-256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
- **Stage-2 pure-Simple bootstrap binary:** `rc-1.0.0-rc.86` (`simple-bootstrap-1.0.0-rc.86-linux-x86_64`, `PHASE=1`, `BUILD_VARIANT=release`, source commit `4c7b648b53d18a2c19e631a76b28204191ebf08c`, `simple-runtime` SHA-256 `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`)

## Inventory Summary (All 104 `verification_pending` TODOs Audited)

- **Total `verification_pending` before Wave 1B:** `104` (P0: 1, P1: 50, P2: 30, P3: 23)
  - Windows-only: `20` (`#726, #862, #919, #929, #931, #936, #941, #948, #998, #1136, #1292, #1439, #1440, #1504, #1505, #1506, #1560, #1568, #1590, #1598`)
  - macOS-only: `10` (`#320, #325, #342, #868, #960, #1103, #1330, #1337, #1347, #1493`)
  - Linux / cross-platform audited: `74`
- **Closed in Wave 1B (genuinely verified green on current `release/1.0.0`):** `2` (both P2: `#1323`, `#1561`)
- **Remaining `verification_pending` after Wave 1B:** `102` (P0: 1, P1: 50, P2: 28, P3: 23)

## Closed TODOs (2)

### 1. TODO #1323 (P2, graphics) — CLOSED

- **Requirement:** Qualify a native executable on Linux or macOS completing `--version`, then run `test/05_perf/graphics_2d/draw_ir_damage_8k_bench.spl` and retain native p50, p95, checksum, RSS, and readback measurements for the 8K case.
- **Verified live at `959e2cf6a3`:**
  - `rc.86 --version`: `Simple v1.0.0-rc.1` (`rc=0`).
  - `crit_1323_leaf_damage_unit` (seed `--mode=interpreter --no-session-daemon`):
    - `test/01_unit/lib/common/ui/draw_ir_retained_damage_spec.spl`: **4/4 PASS** (`386ms`, `rc=0`)
    - `test/01_unit/app/cli/filter_internal_flags_spec.spl`: **5/5 PASS** (`557ms`, `rc=0`)
    - `test/01_unit/app/cli_native_build_main_contract_spec.spl`: **16/16 PASS** (`539ms`, `rc=0`)
  - `crit_1323_native_8k_bench` (`rc.86 native-build --source src/lib --entry-closure --entry test/05_perf/graphics_2d/draw_ir_damage_8k_bench.spl --backend llvm --threads 2`):
    - Build: **PASS** (`rc=0`, 4/4 modules in `12.43s`, 0 errors)
    - Run (`/usr/bin/time -v`, `5.73s` wall, `rc=0`, Max RSS `1,052,132 KiB`):
      - `draw_ir_damage_8k_status=pass`
      - `draw_ir_damage_8k_viewport=7680x4320`
      - `draw_ir_damage_8k_frames=20`
      - `draw_ir_damage_8k_p50_ns=1235966` (warm pass; first pass `1238225`)
      - `draw_ir_damage_8k_p95_ns=1247716` (warm pass; first pass `1575454`)
      - `draw_ir_damage_8k_readback_pixels=33177600`
      - `draw_ir_damage_8k_seed_fallback=false`
      - `draw_ir_damage_8k_receipts_valid=true`
      - `draw_ir_damage_8k_checksum=141975213147783168`
      - `draw_ir_damage_8k_full_frame_mismatches=0`
- **Additional note (transparent):** Under `rc.86 run` interpreter, `cli_native_build_main_contract_spec` passed `16/16` and `filter_internal_flags_spec` passed `5/5`, while `draw_ir_retained_damage_spec` failed example 4 (`Expected 4287253289, got 4279246896`). That Stage-4 interpreter spec criterion remains tracked by linked bug `draw_ir_8k_native_evidence_blocked_2026-08-12.sdn` (`blk_vpl2_drawir_stage4_specs`, untouched here). All acceptance criteria of TODO `#1323` itself are satisfied.

### 2. TODO #1561 (P2, bug) — CLOSED

- **Requirement:** Confirm SCV unit specs pass and confirm cold-init SCV admission wall time `< 30 s` on an idle host (`build/scv` absent, `SIMPLE_LIB=src SIMPLE_SCV_INVENTORY_COLD_INIT=1 <stage2> native-build --entry-closure --entry <hello.spl> --output <hello>`).
- **Verified live at `959e2cf6a3`:**
  - `git diff 4c7b648b53..HEAD -- src/app/compiler_entrypoint/inventory_root_cache.spl`: **0 bytes changed** (`rc.86` contains all 4 `inventory_root_cache.spl` commits: `03f2c99961`, `47cc99188d`, `b993b6ebbe`, `eb95a86b7a`).
  - `crit_o3_1561_scv_unit_specs` (seed `--mode=interpreter --no-session-daemon`):
    - `test/01_unit/app/compiler_entrypoint/inventory_root_cache_spec.spl`: **4/4 PASS**
    - `test/01_unit/app/compiler_entrypoint/scv_admission_visibility_leak_regression_spec.spl`: **3/3 PASS**
    - `test/01_unit/app/compiler_entrypoint/scv_snapshot_index_drift_repro_spec.spl`: **2/2 PASS**
  - `crit_todo1561_reopened_bug` (qualified Stage-2 `rc.86`, `build/scv` deleted, clean `XDG_CACHE_HOME`, fresh `--cache-dir`, load average `12.89 < 32` cores):
    - `[scv] cold-init scan start lines=68202` -> `[scv] cold-init scan done events=22130`
    - `[native-build] Artifact published`
    - Elapsed wall time: **`20.75s`** (`< 30 s` target, down from `386 s`)
    - Max RSS: `994,040 KiB`
    - Build exit status: `0`; compiled binary printed `hello` (`rc=0`).

## Key Live Verification Findings on Remaining Linux/Cross VP TODOs (72 Kept `verification_pending`)

### Newly Observed Live Regressions / Active Failures on `959e2cf6a3`
- **`#448` (P1, crypto):** Seed specs (`aes256_gcm_no_seed_extern_spec` 2/2, `aes_modes_nist_spec` 22/22, `os_crypto_native_link_closure_spec` 3/3) and `ssh-cipher-pure-boundary.shs` PASS, **but `scripts/audit/aes256-gcm-sffi-authority.shs` exited `1`** on `grep -q 'diff = diff | (_u8_at(expected_tag, i) ^ _u8_at(tag, i))' src/lib/common/crypto/aes_gcm.spl`, and `rc.86 native-build` of `native_os_crypto_kat/main.spl` timed out at 240s during 88-module HIR.
- **`#1266` (P3, rendering):** **`scripts/check/check-cpu-hotloop-idiom.shs` FAILED** (`14 designated hot-path file(s) checked, 42 new, 3 stale`) in addition to awaiting post-bootstrap Stage-4 native renderer + MCP smoke.
- **`#1216` (P1, bootstrap):** `library_unit_partition_sources_v1_spec.spl` passed `24/24` on seed, **but `rc.86 run --mode=interpreter library_unit_activation_v1_spec.spl` under `MemoryMax=6G MemorySwapMax=0` still OOM-killed after 8/16 examples**.

### Stage-2 Live Checks Where Fix Postdates `rc.86` or Multi-Hour Campaign Remains
- **`#1257` (P1, compiler):** `check-native-extern-fabrication.shs --selftest` 50/50 PASS, **live `SIMPLE_BINARY=$RC86 sh scripts/check/check-native-extern-fabrication.shs` PASS (`rc=0`)**, `SIMPLE_LINK_RECEIPT=1` warm artifact restore PASS, and linker specs PASS (`hosted_extern_fabrication_fence` 33/33, `hosted_elf_weak_symbol` 8/8, `hosted_extern_scan_failure` 6/6, `native_extern_guard_control` 1/1). Kept `verification_pending` because `2ee98c0cfa` (`native_link_receipt_v1.spl` rollback/shared-pub hardening) landed after `rc.86` (`4c7b648b53`).
- **`#1484` (P1, app):** Seed unit specs pass (`8/8`, `9/9`), but linked bug `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16` is `open`, gated on `native_file_worker_refuses_mcdc_streaming_2026-12-24` whose fix `573a11fd8e` landed after `rc.86`.
- **`#1522` (P1, app):** Seed `typecheck_float_text_default_compile_gate_spec` 4/4 PASS; awaits full Stage-2 `test_runner_build` file-worker unit rebuild (post-`7527fd18f3`).
- **`#1532` (P1, app), `#1536` (P1, seed):** Seed unit specs pass (`12/12`, `21/21`, `4/4`); await Stage-2 `MemoryMax=6G` full-CLI build and `MemoryMax=45G` `stage2-compiler-tests` campaign row.

### Stage-3 / Stage-4 Admitted Full-CLI Producer-Gated (`53` rows)
`rc.86` is a `PHASE=1` slim-core bootstrap package (`simple_test_runner=not-built`; `rc.86 test` returns `CORE-E-OPTIONAL-TOOL`), and producer rows `todo:725` (`blocked`) and `todo:1302` (`open`) remain incomplete. Additionally, live `rc.86 run` tests of `#1229`/`#1232`/`#1233` passed `interpreter_push_value_semantics_spec` (13/13) and `interpreter_mut_param_copyout_direct_spec` (2/2), while `interpreter_backend_walker_slice1_spec` and `interpreter_backend_walker_slice4_spec` timed out at 120s in 533-module HIR lowering.
- **53 rows:** `#347, #360, #441, #442, #443, #444, #445, #447, #449, #490, #752, #754, #767, #782, #784, #785, #786, #790, #905, #913, #956, #1215, #1223, #1227, #1228, #1229, #1230, #1232, #1233, #1251, #1253, #1255, #1259, #1267, #1269, #1296, #1309, #1315, #1322, #1343, #1392, #1394, #1397, #1405, #1406, #1407, #1408, #1410, #1412, #1431, #1514, #1571` (plus `#1266` also listed above under live hotloop regression).
- Fast seed/shell host controls re-verified PASS on `959e2cf6a3`: `#360` (`check-push-must-pass.shs --self-test` 34/34), `#752` (`bootstrap_phase_command_owner_test.shs`), `#754` (`CC=clang check-hosted-text-bytes-abi.shs`), `#790` (`check-mcp-wrapper-contract.shs` + `health_tools_spec` 4/4), `#905` (`ssh-gcm-sffi-v2-authority.shs` 21/21), `#1269` (`check-native-aggregate-empty-option.shs --selftest` 8/8).

### External CI / GitHub Policy (`3` rows)
- **`#958` (P1, linux):** `gh run list --workflow=linux-selfhosted-runtime-smoke.yml --branch release/1.0.0` shows all recent completed runs `cancelled` (latest `52041687709` queued); 0 green runs.
- **`#1529` (P1, compiler):** `gh run list --workflow=phase-ladder.yml --branch release/1.0.0` shows all recent completed runs `cancelled` (latest `52041687824` pending); 0 completed hosted runs.
- **`#1288` (P2, infrastructure):** `gh api repos/ormastes/simple/rulesets/21573650` unchanged (`updated_at: 2026-12-20T16:15:20.927+09:00`), still has `actor_id=2378857 bypass_mode=always` and no `merge_queue`.

### External Owner / Hardware / Display / Model Environment (`6` rows)
- **`#505` (P2, web_render):** Awaits deployed aarch64 Stage-4 binary + Xvfb/lavapipe RenderDoc `.rdc` capture.
- **`#965` (P1, security):** Awaits live OS keystores (`secret-tool`/Keychain/FreeBSD Secret Service), security review, and Stage-4 native receipt.
- **`#1335` (P3, graphics):** `check-gui-vulkan-window.shs --self-check` PASS; awaits Xvfb/Vulkan display replay with Stage-4 provenanced binary.
- **`#1398` (P2, tts):** Awaits external `SLANG_LIVE=1` GGUF models (`OuteTTS-0.2-500M-GGUF`, `Qwen3-ASR-0.6B-GGUF`) + mtmd shim + native timing.
- **`#1436` (P3, web):** `git grep WEB_SHOWCASE_4K_FRAME_BUDGET_MS` confirms owner budget pin is still absent from config/src.
- **`#1572` (P2, gui):** Awaits interactive `DISPLAY`/`WAYLAND_DISPLAY` + `libspl_winit.so` + Stage-4 native + 60-min/30-min real-time soaks.

### SimpleOS / Baremetal Frozen or Incomplete Implementation (`3` rows)
- **`#585` (P2, browser):** `sandboxed_jit_spec.spl` 6/6 PASS on seed; PR #21201 only added `SPL_HOSTED_UNAVAILABLE_WEAK` refusal stubs in `runtime_native.c` — real pure-Simple `rt_jit_*` externs and W^X baremetal non-JIT interpreter fallback remain unimplemented.
- **`#1246` (P2, simpleos):** Awaits live SimpleOS QEMU x86_64 CR3 / x86_32 unavailable-path boot (`src/os` frozen).
- **`#1367` (P3, compiler):** `check-simpleos-vfs-server-roundtrip-ovmf.shs --selftest` 9/9 PASS, but `src/os/services/pcimgr/pcimgr.spl:98` still retains `pcimgr_nth_target_raw` sentinel workaround and live baremetal OVMF boot is absent.
