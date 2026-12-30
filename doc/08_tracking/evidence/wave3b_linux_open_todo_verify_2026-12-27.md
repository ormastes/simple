# Wave 3B Linux/Cross-Platform Open TODO Batch Verification (2026-12-27)

- **Lane:** `wave3b-todo-open-verify`
- **Host:** `linux_x86_64` (32 cores, 61 GiB RAM)
- **Target branch:** `release/1.0.0` (`d7fe03d0de31b2402a2b1996f13191ab6ec850cc`)
- **Rust seed binary:** `fresh-seed-bin/simple` (`959e2cf6a355ad76b41f25e94aefca69e78cbe93`, SHA-256 `56ea32a848154b8415e23cb4816768670732678cb59658c3c09a35753506146c`)
- **Stage-2 pure-Simple bootstrap binary:** `rc-1.0.0-rc.86` (`simple-bootstrap-1.0.0-rc.86-linux-x86_64`, `PHASE=1`, `BUILD_VARIANT=release`, source commit `4c7b648b53d18a2c19e631a76b28204191ebf08c`, `simple-runtime` SHA-256 `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`)

## Inventory Summary (All 233 `open` TODOs Audited)

- **Total `open` before Wave 3B:** `233` (P0: 0, P1: 0, P2: 135, P3: 97, N2: 1)
  - Non-Linux / multi-OS platform legs (Windows / macOS / FreeBSD / RISC-V): `12` (`#0, #345, #472, #474, #507, #870, #938, #972, #973, #975, #1203, #1311`)
  - Linux / cross-platform audited: `221`
- **Closed in Wave 3B (genuinely verified complete on HEAD):** `3` (all P2: `#1481`, `#1585`, `#1600`)
- **Remaining `open` after Wave 3B:** `230` (P2: 132, P3: 97, N2: 1)

## Closed TODOs (3)

### 1. TODO #1481 (P2, compiler) — CLOSED

- **Requirement:** `interpreter_mut_param_copyout_spec` (formerly 5.84 GB) and `interpreter_transfer_err_exit_spec` (formerly 5.75 GB) pass on self-hosted Stage 2 interpreter well below the 6 GiB cap with zero unbound `rt_dict_contains` / `E-SFFI-TIME-003` errors.
- **Verified live at `d7fe03d0de` under strict `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0` with `SIMPLE_LIB=src SIMPLE_BIN=<rc.86>`:**
  - `crit_1481_transfer_err_exit` (`rc.86 run test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl`):
    - **2/2 PASS** (`rc=0`, `65.39s` wall, Max RSS **`1,584,860 KiB`** / `1.51 GiB`, down from `5.75 GiB`).
  - `crit_1481_mut_copyout_stage2` (`rc.86 run test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`):
    - **62/62 PASS** (`rc=0`, `74.17s` wall, Max RSS **`1,897,656 KiB`** / `1.81 GiB`, down from `5.84 GiB`).
- **Additional note (transparent):** Independently corroborated on `linux_aarch64` S2C on 2026-12-25 (`1,302,384 KiB` and `1,269,072 KiB`). Linked bug shard `doc/08_tracking/bug/db/interpreter_copyout_specs_near_6gb_2026-12-15.sdn` retains its separate regression-ceiling-check `test_gap` blocker (`blk_r3c_memory_check_20261225`, untouched here). All acceptance criteria of TODO `#1481` itself are satisfied on Stage 2 (`primary: stage=stage2, execution=interpreter`).

### 2. TODO #1585 (P2, compiler) — CLOSED

- **Requirement:** Fix method dispatch on a trait-typed array element on the native lane so `shape_e_array_element` of `test/01_unit/compiler/codegen/probe_trait_typed_receiver_dispatch.spl` passes without SIGSEGV.
- **Linked bug:** `doc/08_tracking/bug/db/native_trait_typed_return_receiver_unresolved_2026-08-09.sdn` already verified `fixed` on 2026-12-27 (PR #21468).
- **Verified live at `d7fe03d0de`:**
  - Seed (`--mode=interpreter --no-session-daemon`):
    - `test/01_unit/compiler/mir/trait_typed_return_receiver_spec.spl`: **4/4 PASS** (`9.55s`, `rc=0`)
    - `test/01_unit/compiler/mir/trait_object_equality_native_prevention_spec.spl`: **1/1 PASS** (`13.25s`, `rc=0`)
  - `crit_native_reproducer` (`rc.86 native-build --backend llvm --source src/lib --entry-closure`):
    - `test/01_unit/compiler/codegen/probe_trait_typed_receiver_dispatch.spl`: Build **PASS** (`rc=0`, `9.93s`, Max RSS `786,940 KiB`), Run **PASS** (`rc=0`, `1,644 KiB`): all 6/6 shapes (`shape_a_local_var`, `shape_b_struct_field`, `shape_c_return_value`, `shape_c2_return_via_local`, `shape_d_optional_field`, `shape_e_array_element`) printed `TRAIT_RECEIVER PROBE: ALL PASS`.
    - `test/fixtures/native_trait_receiver_resolution/main.spl`: Build **PASS** (`rc=0`, `11.42s`, Max RSS `1,039,248 KiB`), Run **PASS** (`rc=0`, `1,632 KiB`): printed `local A`, `field B`, `optfield D`, `ret C`.
- **Classification update:** Promoted `todo_classification` confidence from `candidate` to `reviewed` with this evidence record.

### 3. TODO #1600 (P2, browser) — CLOSED

- **Requirement:** Remove CN fallback from `_cert_matches_hostname` in `src/lib/gc_async_mut/gpu/browser_engine/net/tls.spl` so certificate metadata descriptions without `san` match no host per RFC 6125 section 6.4.4, with unit spec coverage.
- **Landed fix:** Commit `76ce90907a2d0d91fd8294f3ef96d372560d4b88` (`fix(tls): require SAN for metadata cert hostname matching (todo:1600)`), ancestor of `d7fe03d0de`.
- **Verified live at `d7fe03d0de` (fresh seed `--mode=interpreter --no-session-daemon`):**
  - `crit_1600_tls_policy_san` (`test/01_unit/lib/gc_async_mut/gpu/browser_engine/tls_policy_spec.spl`): **10/10 PASS** (`515ms`, Max RSS `344,144 KiB`, `rc=0`).
  - `crit_1600_https_cred_guard` (`test/01_unit/app/browser/browser_https_credential_and_script_security_spec.spl`): **10/10 PASS** (`18,780ms`, Max RSS `1,832,268 KiB`, `rc=0`).
- **Classification & acceptance updates:** Updated `todo_classification` (`common`, `app_lib.browser_tls`, `implementation`, `reviewed`) and added acceptance criteria and passing receipts for both specs.

## Live Verification Findings on Remaining Open Linux TODOs (230 Kept `open`)

### Live Re-Checks Performed on `d7fe03d0de` (Kept `open`)
- **`#1584` (P2, compiler):** `rc.86` LLVM native-build of `Result<char, text>` unwrap & `match Ok(ch)` probe still outputs empty chars (`unwrap=\nmatch=`); fix commit `cb64456489` postdates `rc.86` (`4c7b648b53`). Awaits post-`cb64456489` Stage-2 rebuild.
- **`#1586` (P2, compiler):** `rc.86` LLVM native-build of `primitive_to_i64_collision.spl` exits `rc=1` at runtime, and `enum_value_own_to_i64.spl` still prints raw pointer address (`104978911158289`).
- **`#1535` (P2, compiler):** Seed specs pass (`3/3`, `6/6`), but `rc.86 run` on the 32k retention fixtures still retains substantial heap (`scalar_loop_32000`: `747,516 KiB`; `index_store_32000`: `969,072 KiB`; `call_32000`: `1,966,480 KiB`).
- **`#1501` (P2, compiler):** Seed specs pass (`1/1`, `6/6`); `rc.86 run` passes `selfhost_plain_fn_receiver_reproducer_spec` (`1/1`, `77.8s`), `interpreter_me_receiver_copyback_direct_spec` (`5/5`, `53.4s`), and `interpreter_free_me_receiver_copyback_direct_spec` (`3/3`, `50.9s`), and `rc.86` LLVM native plain-fn probe passes (`r1=11 r2=10 r3=11 r4=11`), but `rc.86 run` on `selfhost_plain_fn_receiver_prevention_spec.spl` timed out at `240s`.
- **`#1520` (P2, seed):** `opt_dict![k].field` probe passes on `rc.86` LLVM (`12.81s`, `total=42`), seed interpreter, and seed JIT, but seed `native-build` fails on `[E-IMPORT-UNLISTED] EXPR_LAMBDA` in `src/app/cli/native_build_main.spl` and seed `compile --native` refuses `[TryOperator]`; linked bug blocker `blk_seed_rebuild_stage2` remains open.
- **`#1404` (P2, compiler):** `rc.86 run` on `interpreter_backend_index_store_owned_spec.spl` under `MemoryMax=6G` timed out at `240s`.
- **`#1433` (P3, web):** `rc.86` LLVM `native-build` of `bench_web_draw_ir_8k_frame_switch.spl` timed out at `240s`.
- **`#1374` (P2, runtime):** `check-simple-core-runtime-smoke.shs --selftest` failed 2/29 fixtures on missing `rg` (`closure_scan_tool_unavailable:rg`); full pure-runtime TUI smoke unrun on this host.
- **`#1282` (P2, testing):** `check-api-arch-guard.shs` exited `1` (`api_arch_guard_ok=false`).
- **`#1286` (P3, testing):** `check-repo-hygiene.shs` exited `0` (0 new violations), but `scripts/check/repo_hygiene_forbidden_extensions_baseline.txt` still holds 277 baselined forbidden-extension rows including the 29 unretired historical fingerprints.
- **`#1333` (P2, infrastructure):** `check-guard-wiring.shs` exited `1` (`550 baselined as known debt`, `1 copied hook`).
- **`#1601` / `#1602` / `#1603` (P2, crypto):** Confirmed in source on `d7fe03d0de`: `quic_verify_peer_cert_chain` still lives in `src/lib/nogc_async_mut/io/quic/quic_cert_verify.spl` (not yet migrated to `cert_chain_policy.spl`); deprecated `x509_parse_der` still exported from `src/lib/common/crypto/x509.spl:286`; `src/lib/common/cert/dns_name.spl` still notes `std.common.web.public_suffix` belongs to the browser unit above TLS.

### Cluster Breakdown of Remaining 230 Open TODOs

1. **Stage-3 / Stage-4 full-CLI producer-gated (`todo:725`, `todo:1302`, `todo:882`, P4):** `89` (P2: 58, P3: 31)
2. **Unimplemented code / compiler / runtime / browser / JIT feature work:** `53` (P2: 28, P3: 25)
3. **External CI / owner policy / legal / hardware / display / model / remote host:** `27` (P2: 15, P3: 11, N2: 1)
4. **Stage-2 native/interpreter verified failing, timeout, or post-rc.86 rebuild needed:** `26` (P2: 18, P3: 8)
5. **Corpus-wide baseline / ratchet / lint / spec-hygiene burn-down:** `23` (P2: 8, P3: 15)
6. **Non-Linux or multi-OS platform legs (Windows / macOS / FreeBSD / RISC-V):** `12` (P2: 5, P3: 7)
