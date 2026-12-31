# Release 1.0.0 Wave-5 Lane 2 — Honest Linux Stage-2 LLVM & Seed Verification of P1 `verification_pending` TODOs (`2026-12-31`)

## 1. Execution Provenance & Honesty Declaration

- **Wave / Lane:** Wave-5 Lane 2 (Carbon Engineer — Linux Stage-2 LLVM Native VP Verification)
- **Worktree:** `/home/yoon/dev/wt-rel100-w5-vp-verify`
- **Branch:** `work/rel100-w5-vp-verify-20261231`
- **Base Commit (`origin/release/1.0.0`):** `d867c20b2e81510c9cf9d3ea9381646eebd900f4` (`Merge pull request #22674 from ormastes/work/rel100-lane19-open-bugs-wave3`)
- **Host / Environment ID:** `linux_aarch64_gb10` (`Linux spark-f0ce 6.17.0-1032-nvidia #32-Ubuntu SMP PREEMPT_DYNAMIC aarch64 GNU/Linux`, 121 GiB RAM, NVMe storage)
- **Live Stage-2 LLVM Binary (`S2`, `native llvm stage2`):**
  - **Path:** `/home/yoon/.cache/vp-close-20261230/stage23-post22418/stage2/bin/simple`
  - **SHA-256:** `cb46045323563d3e70998e62279b42f62572ce9f844e3bd8fe45ae3c9cb8aafe`
  - **Binary Size:** `85,173,304` bytes
  - **Built From Source SHA:** `90806e7249a567f323b3fb809fcfbc040feb6f65` (`Simple v1.0.2`, `core_host_slim` composition)
  - **Stage Honesty:** `S2` is a real Pure-Simple Stage-2 LLVM native compiler (`native-build`, `compile`, `check`, `run`) built in strict `file -> obj` mode (`SIMPLE_FILE_WORKERS=1`, `--threads 1`). It is **not** an admitted Stage-4 FullCLI: invoking `S2 test` exits with `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`. No run in this document relabels `stage2` as `stage4` or fabricates Windows/off-host/comparator passes.
- **Live Rust Bootstrap Seed (`SEED`, `rust_seed --mode=interpreter`):**
  - **Path:** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`
  - **SHA-256:** `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`
  - **Binary Size:** `132,702,512` bytes
- **Host Comparator & Tool Versions Observed on `linux_aarch64_gb10`:**
  - `clang`: `clang version 23.1.0` (`ea7d852a70e8bdfaf601d6626a760f9771b2c4b4`)
  - `rustc`: `rustc 1.99.1 (58cf8f9c3 2026-10-13)`
  - `python3`: `Python 3.12.3`
  - `node`: `v22.14.0`
  - `go`: `NOT_INSTALLED` (reported honestly as `unavailable`)
  - `bun`: `NOT_INSTALLED` (reported honestly as `unavailable`)
- **Build & Isolation Discipline:**
  - Zero `.sdn` or `.csm` files modified; zero `src/**` files modified; `/home/yoon/dev/simple` untouched.
  - Zero phased or sharded debug builds (`SIMPLE_HIR_SHARDING`, `SIMPLE_MIR_SHARDING`, `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` all unset; `SIMPLE_FILE_WORKERS=1` and `--threads 1` throughout).
  - Every verification command measured with `/usr/bin/time -v` (wall clock, user/sys CPU seconds, peak RSS in KiB). All temporary build outputs, SCV snapshots, and compiled ELF artifacts were hashed and deleted (`0` leftover temp files).

---

## 2. Executive Per-TODO Verdict & Tracking v2 §9 Closure Eligibility

| TODO | Area / Priority | Applicability (`confidence`) | `linux_aarch64_gb10` Live Stage-2 LLVM Native Verdict | `linux_aarch64_gb10` `rust_seed --mode=interpreter` / Host Verdict | Remaining Unmet Criteria / Active Blockers | Tracking v2 §9 Verdict & Close Eligibility |
|---:|---|---|---|---|---|---|
| **`#444`** | `crypto` / `P1` | `common` (`reviewed`) | **PASS (`163/163`, `fails=0`)** — `p444_crypto_native` (`294,528` B) passed X25519 RFC 7748 TV1, TV2, 1-iter, **1,000-iter KAT**, §6.1 ECDH, small-limb carry/clamp/mask/cswap, X448 TV1/1-iter/§6.2 ECDH, and SSH all-zero/0-31-33-len/low-order/high-bit framing checks. | **PASS** — 3/3 shell audits exit `0`; all 7 Curve25519/X448/SSH SSpecs pass **`42/42`** (`0` failed). | `stage4_crypto_docgen_and_coverage` (`route_ref=stage4-native`, `all_required_routes`): requires admitted Stage-4 runner (`todo:725`/`todo:1302`), `spipe-docgen` manuals, and branch coverage per `algorithm_hardening_qualification_2026-11-03.md`; `todo_scope_selectors` also lacks rows for `#444`'s `route_ref` names. | **Stay `verification_pending`** (**Not eligible to close**) |
| **`#759`** | `compiler` / `P1` | `configuration_specific` (`reviewed`) | **PARTIAL / RED (`5/7` SSpec pass, `2/7` fail on `S2` artifact)** — `checked_array_loop` (`106,976` B) passed zero-trip, ASCII/UTF-8 read, `grow`, `alias-grow`, `replace`, positive `[i64]` `word-oob` trap, and bad-arg exit `2`, **but failed 2 native controls**: (1) `[u8]` OOB/negative indices trapped (`rc=1`) instead of `0u8`/relative byte sentinel; (2) `[i64]` negative index `-1` (`word-negative x`) returned `33` (`rc=0`) instead of trapping OOB (`rc=1`). | **PARTIAL (`2/3` files pass)** — `bounds_check_elim_spec` `21/21` PASS, `mir_interp_bounds_check_spec` `7/7` PASS, `llvm_bounds_guard_spec` `3/4` (`1` fail; seed `Module import depth exceeded depth=51 max=50`). | Fix 2 native checked-array semantics divergences (`[u8]` sentinel vs trap; `[i64]` negative index `-1` wrap vs trap), resolve `llvm_bounds_guard_spec` 4th example, run A03/A11 paired p95/memory on admitted `stage=stage4` (`blk_w5_759_stage4_cal`, `todo:725`). | **Stay `verification_pending`** (**Not eligible to close**) |
| **`#761`** | `compiler` / `P1` | `platform_specific` (`reviewed`) | **PASS (all Linux controls green)** — `S2` with `SIMPLE_LINKER=internal --debug-info=none` (`[linker] engine=internal:elf`): unused-math `m10` (`167,568` B) emitted `DT_NEEDED=[libc.so.6]` (`libm.so.6` omitted) and printed `Hello World` (`rc=0`); `hypot(3,4)` (`88,696` B) demand-admitted `DT_NEEDED=[libc.so.6, libm.so.6]` and printed `HYPOT_3_4_OK=true` (`rc=0`). Plus 5/5 live AArch64 dynamic ELF executables (`strong_as_needed`, `strong_no_as_needed` running `CTOR_RAN`, `dead_gc_as_needed`, `retained_root_math`, `weak_no_as_needed`) + 2/2 static refusals passed on Linux kernel `/lib/ld-linux-aarch64.so.1`. | **PASS** — `elf_optional_math_as_needed_spec` **`6/6`** PASS; `internal_elf_as_needed_lib_groups_spec` **`3/3`** PASS; live AArch64 DSO emission spec **`1/1`** PASS. | Active blocker `blk_761_w4_producer_or_env` (`todo:725` admitted source-matched Stage-4 CLI), plus `crit_todo761_as_needed_unit` uses `route_ref=linux_aarch64_seed` with `0` matching rows in `todo_scope_selectors` (`refused_wrong_route` in `tracking_policy_v2.spl:488`). (Also note `--debug-info=none` requirement until internal ELF debug section preservation lands.) | **Stay `verification_pending`** (**Not eligible to close** pending `todo:725` & selector row) |
| **`#728`** | `runtime` / `P1` | `multi_platform` (`reviewed`) | **PARTIAL (Linux `hello_simple` startup & RSS green; core-c network size gates exceed C)** — `hello_simple` (`16,264` B stripped, only `libc.so.6` + `ld-linux-aarch64.so.1`) ran 20-launch direct monotonic mean **`2.081 ms`** (vs C `3.101 ms`) and 10-sample `gnu_time_rss` peak **`936..1,080 kB` (median `1,080 kB`)** (vs C median `876 kB`). Network/mmap core-c binaries built (`32,040..59,896` B vs `5,400..5,568` B C size gates); GPU device export timed out at 900s under `S2 run`. | **PASS** — `test_startup_process_measure.py` **`21/22` ok (`1` Win-only skipped)**; `startup_measurement_admission_spec` **`1/1`** PASS; `startup_receipt_spec` **`5/5`** PASS. | `multi_platform` (`host_os=linux` + `host_os=windows`) `crit_728_win_linux_startup_memory` (`all_required_routes` across `windows_and_linux_stage4`), held-companion `smaps` post-exec memory qualification, Simple mmap/network size gate reduction vs C, and `blk_728_win_linux_startup` (`todo:725`). | **Stay `verification_pending`** (**Not eligible to close**) |
| **`#729`** | `compiler` / `P1` | `multi_platform` (`reviewed`) | **PASS on 5/5 Stage-2 native kernels (incl. A12 sole-owner & A16 4-worker pool)** — A01 `lcg_u32_1m` (`3137965397`), A10 `json_records_10k` (`10000,128891,74634022`), A11 `csr_bfs_100k` (`373171844,87500,8`), A12 `alloc_u32_owned_17` (`853125421`), and A16 `parallel_reduce_pool 17 4` (`550226`, `rc=0`) all passed natively alongside C (`clang -O3`) and Rust (`rustc -O`) comparators for A11 & A12. | **PARTIAL (`17/19` suite checks green)** — `a10_a12_a16_oracle_spec` `3/3` PASS, `tiered_jit_hotspot_spec` `52/52` PASS, `run_suite.shs --selftest-matched-oracle` PASS, 15/17 `matched_*_spec` PASS (`matched_alloc_u32_owned_spec` `2/3` native-only by design; `matched_parallel_reduce_pool_spec` `3/4` private `multicore_green_parallelism` visibility). | `multi_platform` (`linux` + `windows`) full A01-A16 Stage-4 native/JIT/interpreter parity matrix, missing `go` and `bun` comparators on `linux_aarch64_gb10`, `multicore_green_parallelism` visibility export, and `blk_p3_729_full_matrix_stage4`. | **Stay `verification_pending`** (**Not eligible to close**) |
| **`#762`** | `compiler` / `P1` | `configuration_specific` (`reviewed`) | **N/A on `S2` slim-core (`CORE-E-OPTIONAL-TOOL: 'test' not installed`)** — Requires Stage-4 FullCLI (`simple_test_runner`). | **3/3 `todo_acceptance` specs PASS (`52/52`, `4/4`, `9/9`); `30/33` full inventory files PASS (`266` passed, `23` failed)** — **`smf_group_batch_load_spec.spl` improved from `2/8 FAIL` to `9/9 PASS`!** Remaining 3/33 failures: `native_layout_spec` (`0/1`, `[E-IMPORT-UNLISTED] X86_RDI`), `compiler_minimal_app_contract_spec` (`0/9`, `SIMPLE_MINIMAL_APP_BIN_DIR` unset), `execution_intent_source_routes_spec` (`0/13`, requires deployed `bin/simple`). | Admitted Stage-4 FullCLI (`todo:725`, `todo:740`, `blk_762_w4_producer_or_env`), `native_layout_spec` `X86_RDI` selective import fix, M00-M30 native artifacts for `compiler_minimal_app_contract_spec`, and superseding historical `fail` receipt `rcpt_s1w2l2d_762_smf_20261218` in `todo_db.sdn`. | **Stay `verification_pending`** (**Not eligible to close**) |

**Bottom Line:** **`0` of `6`** target P1 TODOs can honestly transition to `closed` today under Tracking v2 §9; all **`6` of `6`** remain `verification_pending` with substantially stronger Stage-2 LLVM native and `d867c20b2e815` seed receipts recorded below.

---

## 3. Extracted `doc/08_tracking/todo/todo_db.sdn` Rows at `d867c20b2e815`

Exact table rows inspected (read-only) from `doc/08_tracking/todo/todo_db.sdn`:

### 3.1 Primary `todos` & `todo_classification`

| ID | Line (`todos` / `todo_classification`) | Status | Applicability | Component | Work Kind | Confidence | `root_owner_ref` |
|---:|---|---|---|---|---|---|---|
| `444` | `L419` / `L2933` | `verification_pending` | `common` | `security` | `implementation` | `reviewed` | `src/os/crypto/curve25519_smalllimb.spl` |
| `728` | `L607` / `L2385` | `verification_pending` | `multi_platform` | `runtime.memory` | `performance` | `reviewed` | `scripts/check/check-startup-size-performance-audit.shs` |
| `729` | `L608` / `L2962` | `verification_pending` | `multi_platform` | `compiler.optimization` | `release_qualification` | `reviewed` | `test/05_perf/algorithms/a10_a12_a16_oracle_spec.spl` |
| `759` | `L638` / `L2492` | `verification_pending` | `configuration_specific` | `compiler.optimization` | `release_qualification` | `reviewed` | `src/compiler/60.mir_opt/mir_opt/bounds_check_elim.spl` |
| `761` | `L640` / `L2494` | `verification_pending` | `platform_specific` | `linker.elf` | `release_qualification` | `reviewed` | `src/compiler/70.backend/linker/elf/reloc_scan.spl` |
| `762` | `L641` / `L2967` | `verification_pending` | `configuration_specific` | `compiler` | `release_qualification` | `reviewed` | `doc/03_plan/compiler/perf/performance_integrated_sspec_verification_2026-12-02.md` |

### 3.2 `todo_scope_selectors`, `todo_acceptance`, Prior `todo_acceptance_receipts`, and `todo_blockers`

- **`#444`**:
  - `todo_scope_selectors`: *(none recorded)*
  - `todo_acceptance`:
    - `L5448`: `w2a_owner_444` -> `test/01_unit/lib/crypto/curve25519_rfc7748_spec.spl` (`route_ref=seed_interpreter`, `policy=one_eligible`)
    - `L5981`: `curve25519_dh_sffi_authority` -> `scripts/audit/curve25519-dh-sffi-authority.shs` (`route_ref=shell-audit`, `policy=one_eligible`)
    - `L5982`: `stage4_crypto_docgen_and_coverage` -> `doc/08_tracking/todo/algorithm_hardening_qualification_2026-11-03.md` (`route_ref=stage4-native`, `policy=all_required_routes`)
    - `L6516`: `crit_444_smalllimb_sffi_audit` -> `scripts/audit/curve25519-smalllimb-sffi-authority.shs` (`route_ref=shell-audit`, `policy=one_eligible`)
    - `L6517`: `crit_444_ssh_kex_boundary_audit` -> `scripts/audit/ssh-kex-pure-push-boundary.shs` (`route_ref=shell-audit`, `policy=one_eligible`)
  - `todo_acceptance_receipts`: `L7320` (`pass`, `42`), `L7321` (`pass`, `4`), `L7944` (`pass`, `10`), `L7945` (`pass`, `1`), `L7946` (`pass`, `1`); **no receipt for `stage4_crypto_docgen_and_coverage`**.
  - `todo_blockers`: *(none in `todo_blockers`; `todos.blocked` narrative cites `todo:1302` Stage-3/4 full CLI & Stage-4 runner qualification).*
- **`#759`**:
  - `todo_scope_selectors`: `L9105-9106` `primary`: `stage=stage4`, `execution=native`.
  - `todo_acceptance`:
    - `L5751`: `crit_todo759_bce_unit` -> `test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5752`: `crit_todo759_llvm_guard` -> `test/01_unit/compiler/backend/llvm_bounds_guard_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5753`: `crit_todo759_mir_interp` -> `test/01_unit/compiler/interpreter/mir_interp_bounds_check_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5754`: `crit_todo759_cal_phase3b` -> `test/03_system/app/compiler/feature/fixtures/checked_array_loop.spl` (`linux_aarch64_phase3b`, `specific_env`)
    - `L5755`: `crit_todo759_stage4_cal_spec` -> `test/03_system/app/compiler/feature/compiler_checked_array_loop_spec.spl` (`primary`, `one_eligible`)
  - `todo_acceptance_receipts`: `L7083-7086` (`pass` at `350814d5f24`), `L8177` (`pass`, `21` at `ee6b148b7d8`); **no receipt for `crit_todo759_stage4_cal_spec`**.
  - `todo_blockers`: `L10172` `blk_w5_759_stage4_cal` (`stage_dependency`, `compiler_checked_array_loop_spec.spl`).
- **`#761`**:
  - `todo_scope_selectors`: `L9107` `primary`: `host_os=linux`.
  - `todo_acceptance`:
    - `L5758`: `crit_todo761_as_needed_unit` -> `test/01_unit/compiler/backend/linker/elf_optional_math_as_needed_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5759`: `crit_todo761_native_dt_needed` -> `src/compiler/70.backend/linker/elf/elf_static_link.spl` (`primary`, `one_eligible`)
  - `todo_acceptance_receipts`: `L7088` (`pass`, `6` at `350814d5f24`); **no receipt in DB yet for `crit_todo761_native_dt_needed`**.
  - `todo_blockers`: `L10140` `blk_761_w4_producer_or_env` (`stage_dependency`, `todo:725`, `"Requires admitted Stage-4 CLI (todo:725) for optional DT_NEEDED ELF execution."`).
- **`#728`**:
  - `todo_scope_selectors`: `L8853-8854` `primary`: `host_os=linux`, `host_os=windows`.
  - `todo_acceptance`:
    - `L6264`: `crit_728_measure_unittest` -> `scripts/check/test_startup_process_measure.py` (`python3_unittest`, `one_eligible`)
    - `L6265`: `crit_728_admission_and_receipt` -> `test/01_unit/app/startup/startup_receipt_spec.spl` (`seed_interp`, `one_eligible`)
    - `L6266`: `crit_728_win_linux_startup_memory` -> `scripts/check/check-startup-size-performance-audit.shs` (`windows_and_linux_stage4`, `all_required_routes`)
  - `todo_acceptance_receipts`: `L7502-7503` (Linux `pass` `21` & `6`), `L8212-8213` (Windows `pass` `19` & `5`); **no receipt for `crit_728_win_linux_startup_memory`**.
  - `todo_blockers`: `L10103` `blk_728_win_linux_startup` (`stage_dependency`, `todo:725`).
- **`#729`**:
  - `todo_scope_selectors`: `L9757-9758` `primary`: `host_os=linux`, `host_os=windows`; `L9943-9947` `linux_aarch64_seed`: `host_os=linux, host_arch=aarch64, execution=interpreter, backend=rust_seed, stage=seed`.
  - `todo_acceptance`:
    - `L5736`: `crit_todo729_a10_a12_a16_oracle` -> `test/05_perf/algorithms/a10_a12_a16_oracle_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5737`: `crit_todo729_tiered_jit` -> `test/01_unit/compiler/interpreter/tiered_jit_hotspot_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5738`: `crit_todo729_full_matrix` -> `doc/03_plan/compiler/startup_performance/minimal_binaries_startup_runtime_performance_2026-12-01.md` (`primary`, `one_eligible` -> upgraded to `all_required_routes` under `multi_platform`)
  - `todo_acceptance_receipts`: `L7073-7074` (`pass` `3` & `52`), `L8058-8059` (`pass` `3` & `52`), `L8060` (`not_run` `0` on `crit_todo729_full_matrix`).
  - `todo_blockers`: `L10038` `blk_p3_729_full_matrix_stage4` (`bootstrap_artifact`).
- **`#762`**:
  - `todo_scope_selectors`: `L9767-9768` `primary`: `stage=stage4`, `execution=native`.
  - `todo_acceptance`:
    - `L5760`: `crit_todo762_tjit` -> `test/01_unit/compiler/interpreter/tiered_jit_hotspot_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5761`: `crit_todo762_aot_edges` -> `test/01_unit/compiler/80.driver/aot_native_output_import_edges_spec.spl` (`linux_aarch64_seed`, `specific_env`)
    - `L5762`: `crit_todo762_smf_batch` -> `test/01_unit/compiler/loader/smf_group_batch_load_spec.spl` (`primary`, `one_eligible`)
  - `todo_acceptance_receipts`: `L7089` (`pass`, `52`), `L7090` (`pass`, `3`), `L7091` (`fail`, `8` on `smf_group_batch_load_spec.spl` at `350814d5f24`).
  - `todo_blockers`: `L10141` `blk_762_w4_producer_or_env` (`stage_dependency`, `todo:725`).

---

## 4. Detailed Verification Runs, Outputs, and Artifact Hashes on `linux_aarch64_gb10`

### 4.1 TODO `#444` — RFC 7748 X25519 / X448 KATs, Small-Limb Arithmetic & SSH KEX Framing

#### A. Host SFFI & Boundary Audits (`host_sh`)
1. `sh scripts/audit/curve25519-dh-sffi-authority.shs` -> **Exit `0`**
   - Output: `Curve25519 DH SFFI authority: PASS (4 scoped raw calls; Result rejects empty-array failure sentinels)`
2. `sh scripts/audit/curve25519-smalllimb-sffi-authority.shs` -> **Exit `0`**
   - Output: `Curve25519 small-limb SFFI authority audit: PASS (1 byte-access call/1 symbol; 1 both/0 one/0 no-provider; 26 serial writes and 9 no-op debug calls removed; fixed ladder/radix arithmetic retained; unchecked 32-byte contracts remain unsafe)`
3. `sh scripts/audit/ssh-kex-pure-push-boundary.shs` -> **Exit `0`**
   - Output: `SSH KEX boundary audit: PASS (113 per-byte foreign calls removed; fixed-width outputs and bounded KDF enforced; raw diagnostics absent)`

#### B. All 7 Curve25519 / X448 / SSH Owner Specs (`rust_seed --mode=interpreter`, SHA-256 `60980a2cfab6...`)
Command template: `SIMPLE_LIB=$WT/src SIMPLE_FILE_WORKERS=1 $SEED test <spec> --mode=interpreter --no-session-daemon`

| Spec File | Passed / Total | Exit | Wall Time | Peak RSS (`kB`) |
|---|---:|---:|---:|---:|
| `test/01_unit/lib/crypto/curve25519_rfc7748_spec.spl` | `10 / 10` | `0` | `0:59.80` | `362,144` |
| `test/01_unit/lib/crypto/curve448_rfc7748_kat_spec.spl` | `7 / 7` | `0` | `1:13.83` | `360,676` |
| `test/01_unit/lib/crypto/curve448_field_boundaries_spec.spl` | `4 / 4` | `0` | `0:06.03` | `361,396` |
| `test/01_unit/lib/crypto/curve448_field_sub_spec.spl` | `2 / 2` | `0` | `0:07.48` | `360,112` |
| `test/01_unit/lib/common/crypto/x25519_rfc7748_kat_spec.spl` | `6 / 6` | `0` | `1:42.18` | `361,736` |
| `test/01_unit/lib/crypto/curve25519_smalllimb_probe_spec.spl` | `6 / 6` | `0` | `0:10.14` | `361,368` |
| `test/01_unit/os/apps/sshd/ssh_x25519_shared_secret_rejection_spec.spl` | `7 / 7` | `0` | `0:46.09` | `361,036` |
| **Total (`7` files)** | **`42 / 42`** | **`0`** | — | — |

#### C. Live Stage-2 LLVM Native Execution (`native llvm stage2`, `S2` SHA-256 `cb4604532356...`)
- **Build Command:**
  ```bash
  SIMPLE_LIB=$WT/src SIMPLE_FILE_WORKERS=1 SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=1 \
    $S2 native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap \
    --mode one-binary --threads 1 \
    --source src/os/crypto --source src/os/apps/sshd --source src/lib/common \
    --entry-closure --entry build/w5_vp_probes/p444_crypto_native.spl \
    --cache-dir <tmp_cache> -o <tmp_out>/p444_crypto_native
  ```
- **Compiled Native Binary:** `294,528` bytes, `sha256: b024fc5165912d0c208dd4bacd503383c21559956f687f4194d6f2863af9ff10` (`exit=0`, wall `7:29.91`, peak RSS `3,084,148 kB`).
- **Native Execution Output:**
  ```text
  P444_STAGE2_NATIVE_VERDICT checks=163 fails=0
  ```
  (`exit=0`, wall `0:34.29`, user `16.52s`, sys `1.12s`, peak RSS `1,540,124 kB`).
- **Coverage of the 163 Native Checks:**
  - `os.crypto.curve25519.{x25519, x25519_base}`: RFC 7748 §5.2 TV1, TV2, 1-iteration (`422c8e7a...`), **full 1,000-iteration Montgomery ladder KAT** (`684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51`), and §6.1 Alice/Bob keygen + bidirectional ECDH (`8` checks).
  - `os.crypto.curve25519_smalllimb`: `_load3`, `_load4`, `x25519_smalllimb_clamp_probe`, `x25519_smalllimb_roundtrip_probe == x25519_smalllimb_mask_probe`, `fe_cswap` swap=0/1 (`6` checks).
  - `os.crypto.curve448.{x448_scalar_mult, x448_dh}`: RFC 7748 §5.2 TV1, 1-iteration (`3f482c8a...`), and §6.2 bidirectional ECDH (`4` checks).
  - `os.apps.sshd.{ssh_kex_primitives, ssh_kex_core}`: all-zero 32-byte rejection, empty/31-byte/33-byte rejection (`4` checks), nonzero byte acceptance across all `32 × 4` positions/bit-patterns (`128` checks), malformed key/peer lengths `0/31/33` rejected before scalar mult (`6` checks), low-order peers `0` and `1` with/without high-bit `0x80` rejected (`4` checks), and exact 32-byte RFC 7748 §6.1 shared secret in both directions + high-bit-masked peer (`3` checks).

---

### 4.2 TODO `#759` — Safe Checked Array Lowering & Native Codegen Controls

#### A. Seed Interpreter Unit Specs (`rust_seed --mode=interpreter`)
- `test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl`: **`21 / 21` PASS** (`exit=0`, wall `0:20.23`, peak RSS `908,468 kB`).
- `test/01_unit/compiler/interpreter/mir_interp_bounds_check_spec.spl`: **`7 / 7` PASS** (`exit=0`, wall `0:17.56`, peak RSS `816,148 kB`).
- `test/01_unit/compiler/backend/llvm_bounds_guard_spec.spl`: **`3 / 4` PASS, `1` FAIL** (`exit=1`, wall `1:11.26`, peak RSS `3,013,256 kB`; hits Rust seed interpreter `Module import depth exceeded depth=51 max=50` while loading `compiler.backend` facade `[use-warning] MirToLlvm`).

#### B. Live Stage-2 LLVM Native Build & Execution of `checked_array_loop.spl` (`native llvm stage2`)
- **Build Command:**
  ```bash
  SIMPLE_LIB=$WT/src SIMPLE_FILE_WORKERS=1 SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=1 \
    $S2 native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap \
    --mode one-binary --threads 1 --source src/lib --entry-closure \
    --entry test/03_system/app/compiler/feature/fixtures/checked_array_loop.spl \
    --cache-dir <tmp_cache> -o <tmp_out>/checked_array_loop
  ```
- **Compiled Native Binary:** `106,976` bytes, `sha256: e005c1dd7dc110580a6f96d3c2cacfd5c36660138f2b54564161d1984cb6a0b7` (fixture `sha256`: verified by `compiler_checked_array_loop_spec.spl`; build `exit=0`, wall `2:04.33`, peak RSS `927,136 kB`).
- **Acceptance SSpec Execution (`compiler_checked_array_loop_spec.spl` bound to the live Stage-2 LLVM binary & receipt):**
  - Verdict: `SPEC FILE VERDICT: test/03_system/app/compiler/feature/compiler_checked_array_loop_spec.spl outcome=ERROR declared>=7 executed=7 passed=5 failed=2` (`exit=1`, wall `0:13.39`, peak RSS `355,664 kB`).
  - **5 Passing `it` Blocks on Live Stage-2 Native Artifact:**
    1. `✓ preserves zero trips and reads runtime ASCII and UTF-8 bytes` (`read "" -> 0`, `read "A" -> 65`, `read "abc" -> 294`, `read "é" -> 364`)
    2. `✓ observes growth and replacement rather than reusing stale lengths` (`grow -> 6`, `alias-grow -> 6`, `replace -> 1`)
    3. `✓ preserves generic word-array out-of-bounds traps` (`word-oob ""` and `word-oob "abc"` both exit `1` with `"bounds"` on stderr and empty stdout)
    4. `✓ rejects a missing or unknown fixture mode` (empty args and `unknown ""` both exit `2`)
    5. `✓ rejects missing stale and duplicate artifact identity fields`
  - **2 Failing `it` Blocks (Real Stage-2 Native Codegen Divergences Found):**
    1. `✗ preserves the byte API sentinel on invalid checked indices`: `[u8]` indexing (`oob`, `extreme-low`, `extreme-high`, `negative`) in the Stage-2 LLVM binary traps with `exit=1` and stderr `error: semantic: array index out of bounds: index is 0 but length is 0` (etc.) rather than returning the `0u8` sentinel (`"0\n"`) or negative-relative byte (`"99\n"`).
    2. `✗ traps negative generic word indices computed from input`: `[i64]` indexing with runtime `-1` (`word-negative x` on `[11, 22, 33]`) exited `0` with stdout `"33\n"` (negative-relative wraparound via `index_check`) instead of trapping with `exit=1` and `"bounds"` on stderr.

---

### 4.3 TODO `#761` — Pure-Simple Internal ELF Linker Optional Math DSO (`DT_NEEDED`) Retention

#### A. Seed Interpreter Linker Unit Specs (`rust_seed --mode=interpreter`)
- `test/01_unit/compiler/backend/linker/elf_optional_math_as_needed_spec.spl`: **`6 / 6` PASS** (`exit=0`, wall `0:13.30`, peak RSS `359,336 kB`).
- `test/01_unit/compiler/backend/linker/internal_elf_as_needed_lib_groups_spec.spl`: **`3 / 3` PASS** (`exit=0`, wall `0:17.58`, peak RSS `470,692 kB`).

#### B. Live Stage-2 LLVM Production `SIMPLE_LINKER=internal` Native Builds & Execution (`native llvm stage2`)
- **Debug-Section Guard Note:** Invoking `SIMPLE_LINKER=internal $S2 native-build` without `--debug-info=none` exits `2` fail-closed with `Error: BUILD-MODE-E-INTERNAL-DEBUG: internal linker does not yet preserve debug sections; pass --linker=lld or --debug-info=none`. Passing `--debug-info=none` engages the Pure-Simple internal ELF engine (`[linker] engine=internal:elf`).
- **Control 1 — Unused Math (`minimal_app_m10.spl`, `SIMPLE_LINKER=internal --debug-info=none`):**
  - Build: `exit=0`, wall `3:46.57`, peak RSS `784,860 kB`.
  - Artifact: `p761_m10_no_math` (`167,568` bytes, `sha256: d5e18939a364246874964aaab47c7f11d1789c60776084b852944e3ffa4bbe0d`).
  - `readelf -d` `DT_NEEDED`: **`libc.so.6` only (`libm.so.6` omitted!)**.
  - Native Execution on `linux_aarch64_gb10`: stdout `Hello World`, `exit=0`, peak RSS `3,496 kB`.
- **Control 2 — Live Strong Math (`p761_math_hypot.spl` calling `extern fn hypot(3.0, 4.0)`, `SIMPLE_LINKER=internal --debug-info=none`):**
  - Build: `exit=0`, wall `0:20.36`, peak RSS `1,162,956 kB`, stderr witness `[linker] engine=internal:elf output=...`.
  - Artifact: `p761_math_hypot` (`88,696` bytes, `sha256: f68fe22ae6f76f26ac49f45d85c74ed5df93028e1a81d3794d2d6545a7fef60d`).
  - `readelf -d` `DT_NEEDED`: **`libc.so.6,libm.so.6` (`libm.so.6` demand-admitted!)**.
  - Native Execution on `linux_aarch64_gb10`: stdout `HYPOT_3_4_OK=true`, `exit=0`, peak RSS `3,520 kB`.

#### C. Live AArch64 `elf_link_with_operations` DSO Controls Executed Directly on Linux Kernel (`/lib/ld-linux-aarch64.so.1`)
Emitted via `compiler.backend.linker.elf.elf_static_link.elf_link_with_operations` (`RelocArch.AArch64`, `ELF_LINK_DYNAMIC_EXEC` / `ELF_LINK_STATIC_EXEC`; emission wall `0:06.11`, peak RSS `355,376 kB`) against real `aarch64` objects and shared libraries (`libctor_a64.so.1` with `__attribute__((constructor))` writing `CTOR_RAN\n`; `libmath_a64.so.1` exporting `opt_math_add(19, 23) -> 42`):

| Control Binary | Policy (`as_needed` / `gc_sections`) | Bytes | SHA-256 | Emitted `DT_NEEDED` (`readelf -d`) | Live Linux Kernel Exec (`rc` / `stdout`) |
|---|---|---:|---|---|---|
| `bin_strong_as_needed` | `as_needed=true`, `gc=true`, explicit ctor DSO + `optional_system_math` | `68,000` | `6a40e75fd938a1c8273c67491d5afaa0073e48d48c260861345a79a2f80f2efd` | `libmath_a64.so.1` *(unused ctor DSO pruned)* | `rc=42`, `stdout=""` |
| `bin_strong_no_as_needed` | `as_needed=false`, `gc=true`, explicit ctor DSO + `optional_system_math` | `68,000` | `6604c7c1c93d700b80e9f0eee107bf1049852ced1a592bfe6603d8c585e03670` | `libctor_a64.so.1,libmath_a64.so.1` *(ctor preserved)* | `rc=42`, `stdout="CTOR_RAN"` |
| `bin_dead_gc_as_needed` | `as_needed=true`, `gc=true`, dead-section math ref + nonexistent optional DSO | `2,928` | `bda6d1835e463945d1b924f6b8dfaa2af2f06fabd9aaf10d688aba5032b90377` | `NONE` *(dead math ref GC'd before DSO open)* | `rc=0`, `stdout=""` |
| `bin_retained_root_math` | `as_needed=true`, `gc=true`, `retained_symbols=["dead_math_caller"]` | `68,064` | `70ff2a414046b1400dbd386d7bfb4ebbf89d5f0ba22073a4f21425649d65537c` | `libmath_a64.so.1` *(retained root demands math)* | `rc=0`, `stdout=""` |
| `bin_weak_no_as_needed` | `as_needed=false`, `gc=true`, weak-only math ref + nonexistent optional DSO | `3,288` | `1e2a0bab0f0b69015854268d5fb3c83f0ccbf6c9aafa9fe834eb302e25af657b` | `NONE` *(weak ref skips `optional_system_math`)* | `rc=0`, `stdout=""` |
| Static refusals (`2` cases) | `ELF_LINK_STATIC_EXEC` with `optional_system_math` or `as_needed=true` | — | — | Refused fail-closed (`is_err() == true`, `"static link"`) | — |

---

### 4.4 TODO `#728` — Direct-Startup Measurement & Short-Process Peak Memory (`linux_aarch64_gb10`)

#### A. Portable Controller Unittests & Receipt Specs
- `python3 scripts/check/test_startup_process_measure.py -v`: **`22` tests, `21` PASS, `1` skipped (`test_windows_memory_timeout_does_not_wait_for_inherited_output_handles`)**, `exit=0`, wall `1:28.57`, peak RSS `17,728 kB`.
- `test/03_system/app/compiler/feature/startup_measurement_admission_spec.spl`: **`1 / 1` PASS** (`exit=0`, wall `1:30.68`, peak RSS `359,100 kB`).
- `test/01_unit/app/startup/startup_receipt_spec.spl`: **`5 / 5` PASS** (`exit=0`, wall `0:05.94`, peak RSS `359,580 kB`).

#### B. Live Stage-2 LLVM Native Minimal Artifacts, Direct Monotonic Launch & `gnu_time_rss` Peak Memory
Built via `SIMPLE_BINARY=$S2 sh scripts/check/check-startup-size-performance-audit.shs`:

| Stage-2 LLVM / C Baseline Artifact | Stripped Bytes | SHA-256 | Loaded Shared Libraries (`ldd`) | 20-Run Mean Direct Launch (`ms`) | 10-Sample `gnu_time_rss` (`kB`, min..median..max) |
|---|---:|---|---|---:|---|
| `hello_c` (`clang -Os -s`) | `5,016` | `d1c03ebc25e446ae4a54c8f2738e63490742541fe74cffe7307130aa5cdb2f0d` | `libc.so.6,/lib/ld-linux-aarch64.so.1` (`1,722,920` B) | `3.101 ms` | `876 .. 876 .. 928 kB` |
| `hello_simple` (`S2` `core-c-bootstrap --strip --opt-level=aggressive`) | `16,264` | `f61cb215f431242e0a89af6fc255e21c8a191a2fbe4e21d0ca03d2093d70e144` | `libc.so.6,/lib/ld-linux-aarch64.so.1` (`1,722,920` B) | **`2.081 ms`** | `936 .. 1,080 .. 1,080 kB` |
| `simple_mmap_preload` (`S2` `--strip`) | `59,896` | `db6d58f2b9374f31d0c2ac1661f3a2e4e0a8933c5d41b3385841bf8a92f841a4` | *(vs C `mmap_preload_argparse_c` `5,568` B — exceeds C size gate)* | — | — |
| `simple_tcp_connect` (`S2` `--strip`) | `32,040` | `ec52a7e9eaa77d46ef00413f4ff39ab8bf97b6a11f6eaecd7a8036d86de0243a` | *(vs C `tcp_connect_c` `5,400` B — exceeds C size gate)* | — | — |
| `simple_udp_send` (`S2` `--strip`) | `32,056` | `d89505ef419055fc3cd6c33f828312bfe62c03b94cac59090bbc02afa5ca8192` | *(vs C `udp_send_c` `5,416` B — exceeds C size gate)* | — | — |
| `simple_http_plain` (`S2` `--strip`) | `32,072` | `020694b4a9e617638db49502841dc61db6b630d6d9e3092b5ae49c8068fcb6d7` | *(vs C `http_plain_c` `5,504` B — exceeds C size gate)* | — | — |
| `simple_https_openssl` (`S2` `--strip`) | `32,336` | `b1b0edc41b5faf2af31ae4a66ccadd5f4806615f1ea30ec3892d243a7d73b464` | *(vs C `https_openssl_c` `6,384` B)* | — | — |
| `simple_https_tls` (`S2` `--strip`) | `54,944` | `d7eb4baded95bd6f5c69e301a002e1e77e0a77280e10d5a40fc17ca97572ae42` | — | — | — |

*(Note: per §7.2 of `minimal_binaries_startup_runtime_performance_2026-12-01.md`, `gnu_time_rss` reports `ru_maxrss` observer lifecycle high-water in KiB on Linux; held-companion `/proc/<pid>/smaps_rollup` PSS/private-dirty inspection and native Windows `PROCESS_MEMORY_COUNTERS_EX2` working-set/private-commit receipts remain open.)*

---

### 4.5 TODO `#729` — A01–A16 Common Algorithm Suite & Cross-Language Oracles (`linux_aarch64_gb10`)

#### A. Seed Interpreter Oracles & Matched Cross-Language Specs (`rust_seed --mode=interpreter`)
- `test/05_perf/algorithms/a10_a12_a16_oracle_spec.spl`: **`3 / 3` PASS** (`exit=0`, wall `0:08.54`, peak RSS `357,516 kB`).
- `test/01_unit/compiler/interpreter/tiered_jit_hotspot_spec.spl`: **`52 / 52` PASS** (`exit=0`, wall `0:23.37`, peak RSS `856,712 kB`).
- `sh test/05_perf/cross_language_suite/run_suite.shs --selftest-matched-oracle`: **PASS** (`exit=0`, wall `0:04.46`, peak RSS `31,248 kB`).
- Matched suite SSpecs (`17` files total across Batch A):
  - **15 / 17 PASS (`0` failures):** `matched_lcg_u32_spec` (`3/3`), `matched_array_u32_spec` (`3/3`), `matched_sieve_u8_spec` (`3/3`), `matched_sort_i32_spec` (`4/4`), `matched_search_i32_spec` (`3/3`), `matched_map_i32_spec` (`3/3`), `matched_text_bytes_spec` (`4/4`), `matched_adler32_bytes_spec` (`3/3`), `matched_json_records_spec` (`4/4`), `matched_csr_bfs_spec` (`3/3`), `matched_csr_bfs_capacity_spec` (`5/5`), `matched_dot_f64_spec` (`3/3`), `matched_matmul_f64_spec` (`3/3`), `matched_fib_i64_spec` (`2/2`), `matched_oracle_contract_spec` (`4/4`).
  - **2 / 17 Expected/Observed Interpreter Failures:**
    1. `matched_alloc_u32_owned_spec.spl`: `2/3` PASS, `1/3` FAIL (`requires actual compiled ownership and verifies release before success` — by design refuses interpreter mode; verified **PASS** natively on Stage-2 LLVM below!).
    2. `matched_parallel_reduce_pool_spec.spl`: `3/4` PASS, `1/4` FAIL (`semantic: private fn multicore_green_parallelism of module src/lib/nogc_async_mut/concurrent/multicore_green.spl is not visible to src/app/compiler_perf/matched_parallel_reduce_pool.spl`; verified **PASS** natively on Stage-2 LLVM below!).

#### B. Live Stage-2 LLVM Native Matched Workloads + C (`clang -O3`) & Rust (`rustc -O`) Comparators
*(Note: `go` and `bun` are `unavailable` / `NOT_INSTALLED` on `linux_aarch64_gb10`.)*

| Workload (`Args`) | Engine / Mode | Artifact Bytes | Artifact SHA-256 | Exact Verified Output | Exec Wall (`s`) | Exec Peak RSS (`kB`) |
|---|---|---:|---|---|---:|---:|
| **A01 `lcg_u32_1m`** (`123456789 1000000`) | `native llvm stage2` | `91,056` | `b5e4644f300a33e83980a2e28669aa2832e73fb620a9e7c0d930dd8efb93f9d7` | `lcg_u32=3137965397` (`rc=0`) | `0:00.26` | `2,976` |
| **A10 `json_records_10k`** (`10000`) | `native llvm stage2` | `165,392` | `a112eaa7f7d58b3b9a6b4a31775a23982ff48a46347e25d4732935e59c408556` | `json_records=10000,128891,74634022` (`rc=0`) | `0:00.16` | `6,724` |
| **A11 `csr_bfs_100k`** (`100000 8`) | `native llvm stage2` | `117,240` | `967b7e80c41d3c8f43cce9eb5496b2084e27ff15f75819b3c459b5b5a12c15f6` | `csr_bfs=373171844,87500,8` (`rc=0`) | `0:00.49` | `9,736` |
| **A11 `csr_bfs_100k`** (`100000 8`) | `clang 23.1.0 -O3` | `10,712` | `97cd554f7a1037344369461079a04168ed4d988f4b178ad921a99f6e5b1de725` | `csr_bfs=373171844,87500,8` (`rc=0`) | `0:00.13` | `5,580` |
| **A11 `csr_bfs_100k`** (`100000 8`) | `rustc 1.99.1 -O` | `4,653,640` | `0f89e92f1d25a84c5ffe8e6843387222f1a0732ba618b3f862d8c34b761f11e1` | `csr_bfs=373171844,87500,8` (`rc=0`) | `0:00.04` | `5,816` |
| **A12 `alloc_u32_owned_17`** (`17`) | `native llvm stage2` | `156,944` | `395df99cbced58382d2f06464d5827596134a1f22472ffcd75f65f08915647b8` | `alloc_u32_owned=853125421` (`rc=0`) | `0:00.00` | `2,992` |
| **A12 `alloc_u32_owned_17`** (`17`) | `clang 23.1.0 -O3` | `11,472` | `65ccf0871dff91bbb6158632002e34f26ca797eade87aebbbe8920e5fe75a8a8` | `alloc_u32_owned=853125421` (`rc=0`) | `0:00.00` | `1,620` |
| **A12 `alloc_u32_owned_17`** (`17`) | `rustc 1.99.1 -O` | `4,653,184` | `fe1a54e5aef5087a3737e7f0ca8b4cc52b3f614a409e6099448565715157ef43` | `alloc_u32_owned=853125421` (`rc=0`) | `0:00.00` | `1,664` |
| **A16 `parallel_reduce_pool`** (`17 4`) | `native llvm stage2` | `174,024` | `3a270eb75b87160866f55096314bc53ddff46d5c467ad09ddca1ec1e1ce99866` | `parallel_reduce_pool=550226` (`rc=0`, 4-worker witness PASS!) | `0:00.00` | `2,984` |

---

### 4.6 TODO `#762` — Complete 33-File Integrated Performance SSpec Inventory (`d867c20b2e815`)

Executed every one of the 33 unique SSpec files listed in `doc/03_plan/compiler/perf/performance_integrated_sspec_verification_2026-12-02.md` on `linux_aarch64_gb10` via `SIMPLE_LIB=$WT/src SIMPLE_FILE_WORKERS=1 $SEED test <spec> --mode=interpreter --no-session-daemon` (`S2` slim-core lacks optional `test` subcommand):

- **30 / 33 files PASS (`266` passed examples, `0` failed across those 30 files)** — including **`smf_group_batch_load_spec.spl` `9/9 PASS`** (resolving the 2026-12-18 `2/8` failure on `linux_aarch64_gb10`!).
- **3 / 33 files FAIL (`23` failed examples total):**
  1. `test/01_unit/compiler/backend/native_layout_spec.spl`: `0/1` (`error: semantic: [E-IMPORT-UNLISTED] X86_RDI is declared in src/compiler/70.backend/backend/native/mach_inst.spl which is imported selectively without listing X86_RDI`, `declared>=8 executed=0`).
  2. `test/03_system/app/compiler/feature/compiler_minimal_app_contract_spec.spl`: `0/9` (`MissingEvidence: supply SIMPLE_MINIMAL_APP_BIN_DIR with independent native artifacts`).
  3. `test/02_integration/app/cli/execution_intent_source_routes_spec.spl`: `0/13` (spawns self-hosted `bin/simple`, absent in clean worktree pending Stage-4 FullCLI admission).

| # | PR | Inventory SSpec Path | Verdict | Passed / Total | Exit | Wall Time | Peak RSS (`kB`) |
|---:|---:|---|---|---:|---:|---:|---:|
| 1 | 13581 | `test/01_unit/compiler/backend/native_layout_spec.spl` | `FAIL` (`E-IMPORT-UNLISTED: X86_RDI`) | `0 / 1` | `1` | `0:14.16` | `774,560` |
| 2 | 13588 | `test/03_system/app/compiler/feature/startup_measurement_admission_spec.spl` | `PASS` | `1 / 1` | `0` | `1:30.68` | `359,100` |
| 3 | 13589 | `test/03_system/app/compiler/feature/compiler_minimal_app_contract_spec.spl` | `FAIL` (`MissingEvidence: SIMPLE_MINIMAL_APP_BIN_DIR`) | `0 / 9` | `1` | `0:07.82` | `359,116` |
| 4 | 13590 | `test/01_unit/app/cli/execution_intent_resolution_spec.spl` | `PASS` | `8 / 8` | `0` | `0:08.56` | `359,300` |
| 5 | 13590 | `test/02_integration/app/cli/execution_intent_source_routes_spec.spl` | `FAIL` (`bin/simple` absent) | `0 / 13` | `1` | `0:10.01` | `359,608` |
| 6 | 13593 | `test/01_unit/compiler/loader/smf_group_batch_load_spec.spl` | **`PASS` (was `2/8` FAIL)** | **`9 / 9`** | `0` | `1:04.18` | `2,964,152` |
| 7 | 13594 | `test/05_perf/cross_language_suite/matched_text_bytes_spec.spl` | `PASS` | `4 / 4` | `0` | `0:08.62` | `357,604` |
| 8 | 13596 | `test/05_perf/cross_language_suite/matched_array_u32_spec.spl` | `PASS` | `3 / 3` | `0` | `0:05.16` | `357,388` |
| 9 | 13596 | `test/05_perf/cross_language_suite/matched_lcg_u32_spec.spl` | `PASS` | `3 / 3` | `0` | `0:02.79` | `358,108` |
| 10 | 13596 | `test/05_perf/cross_language_suite/matched_oracle_contract_spec.spl` | `PASS` | `4 / 4` | `0` | `0:11.28` | `357,936` |
| 11 | 13598 | `test/05_perf/cross_language_suite/matched_csr_bfs_spec.spl` | `PASS` | `3 / 3` | `0` | `0:06.55` | `357,536` |
| 12 | 13598 | `test/05_perf/cross_language_suite/matched_sort_i32_spec.spl` | `PASS` | `4 / 4` | `0` | `0:05.21` | `357,128` |
| 13 | 13599 | `test/01_unit/lib/tiny/tiny_tui_reuse_spec.spl` | `PASS` | `8 / 8` | `0` | `0:07.57` | `357,300` |
| 14 | 13601 | `test/01_unit/runtime/startup_argument_filter_spec.spl` | `PASS` | `1 / 1` | `0` | `0:12.49` | `357,940` |
| 15 | 13623+13633 | `test/01_unit/runtime/typed_words_hot_read_spec.spl` | `PASS` | `4 / 4` | `0` | `0:04.07` | `357,752` |
| 16 | 13654 | `test/01_unit/runtime/literal_intern_sparse_spec.spl` | `PASS` | `1 / 1` | `0` | `0:03.70` | `357,916` |
| 17 | 13656 | `test/01_unit/compiler/frontend/aop_weaving_config_spec.spl` | `PASS` | `18 / 18` | `0` | `0:04.09` | `357,608` |
| 18 | 13658 | `test/01_unit/compiler/hir/generic_projection_draft_v2_spec.spl` | `PASS` | `9 / 9` | `0` | `0:45.41` | `775,736` |
| 19 | 13660 | `test/01_unit/compiler/cache/macro_reference_projector_spec.spl` | `PASS` | `13 / 13` | `0` | `0:21.95` | `372,268` |
| 20 | 13662 | `test/01_unit/compiler/80.driver/aot_native_output_import_edges_spec.spl` | `PASS` | `4 / 4` | `0` | `1:04.46` | `754,112` |
| 21 | 13666 | `test/03_system/app/compiler/feature/native_file_receipt_rank_spec.spl` | `PASS` | `8 / 8` | `0` | `0:05.81` | `357,880` |
| 22 | 13671 | `test/01_unit/lib/scv/scv_object_field_spec.spl` | `PASS` | `3 / 3` | `0` | `0:05.87` | `357,976` |
| 23 | 13673 | `test/01_unit/compiler/hir/call_site_arity_spec.spl` | `PASS` | `7 / 7` | `0` | `0:56.20` | `838,132` |
| 24 | 13675 | `test/01_unit/compiler/mir/mir_json_escape_spec.spl` | `PASS` | `5 / 5` | `0` | `0:12.68` | `789,296` |
| 25 | 13676 | `test/01_unit/compiler/frontend/declaration_intent_index_v1_spec.spl` | `PASS` | `3 / 3` | `0` | `0:04.97` | `357,176` |
| 26 | 13677 | `test/01_unit/compiler/hir/module_surface_selected_exports_v1_spec.spl` | `PASS` | `15 / 15` | `0` | `1:02.73` | `793,828` |
| 27 | 13679 | `test/01_unit/compiler/hir/exhaustiveness/value_match_membership_index_spec.spl` | `PASS` | `4 / 4` | `0` | `0:09.71` | `357,252` |
| 28 | 13681 | `test/01_unit/compiler/frontend/octal_literal_digit_parse_source_spec.spl` | `PASS` | `4 / 4` | `0` | `0:10.94` | `358,772` |
| 29 | 13682 | `test/01_unit/compiler/mir_opt/var_reassign_analysis_spec.spl` | `PASS` | `31 / 31` | `0` | `0:23.70` | `994,888` |
| 30 | 13683 | `test/01_unit/compiler/cache/action_key_macro_header_spec.spl` | `PASS` | `4 / 4` | `0` | `0:05.32` | `357,776` |
| 31 | 13684 | `test/01_unit/compiler/hir/if_val_payload_owner_spec.spl` | `PASS` | `4 / 4` | `0` | `0:18.43` | `811,732` |
| 32 | 13689 | `test/01_unit/compiler/interpreter/tiered_jit_hotspot_spec.spl` | `PASS` | `52 / 52` | `0` | `0:23.37` | `856,712` |
| 33 | 13692 | `test/01_unit/compiler/mir/loop_module_shape_schema_v1_spec.spl` | `PASS` | `1 / 1` | `0` | `0:08.77` | `353,980` |

---

## 5. Consolidated Perf, Memory & Storage Table (`/usr/bin/time -v`)

### 5.1 Stage-2 LLVM Native Builds & Representative Executions (`linux_aarch64_gb10`)

| TODO | Step / Command Label | Binary & Mode | Exit | Wall Time | User (`s`) | Sys (`s`) | Peak RSS (`kB`) | Emitted Artifact Bytes (`0` retained after cleanup) |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| `444` | `s2_build_p444_crypto_native_narrow` | `S2` `native llvm stage2` (`--threads 1`) | `0` | `7:29.91` | `155.31` | `47.47` | `3,084,148` | `294,528` B (`p444_crypto_native`) |
| `444` | `s2_run_p444_crypto_native` (`163/163` KATs incl. 1000-iter) | `p444_crypto_native` (`native llvm stage2`) | `0` | `0:34.29` | `16.52` | `1.12` | `1,540,124` | — |
| `759` | `s2_build_checked_array_loop` | `S2` `native llvm stage2` (`--threads 1`) | `0` | `2:04.33` | `34.44` | `9.12` | `927,136` | `106,976` B (`checked_array_loop`) |
| `759` | `compiler_checked_array_loop_spec_on_s2_artifact` (`5/7` pass) | `SEED` + `S2` native artifact | `1` | `0:13.39` | `3.09` | `0.59` | `355,664` | — |
| `761` | `s2_internal_elf_build_m10_no_math_nodbg` | `S2` `SIMPLE_LINKER=internal --debug-info=none` | `0` | `3:46.57` | `84.46` | `19.58` | `784,860` | `167,568` B (`DT_NEEDED=libc.so.6`) |
| `761` | `s2_internal_elf_verify_m10_no_math` | `p761_m10_no_math` (`native llvm stage2`) | `0` | `0:00.11` | `0.00` | `0.00` | `3,496` | — |
| `761` | `s2_internal_elf_build_math_hypot_nodbg` | `S2` `SIMPLE_LINKER=internal --debug-info=none` | `0` | `0:20.36` | `8.76` | `3.07` | `1,162,956` | `88,696` B (`DT_NEEDED=libc.so.6,libm.so.6`) |
| `761` | `s2_internal_elf_verify_math_hypot` | `p761_math_hypot` (`native llvm stage2`) | `0` | `0:00.00` | `0.00` | `0.00` | `3,520` | — |
| `761` | `p761_a64_spec` + 5 live AArch64 ELF DSO executions | `SEED` emit + Linux AArch64 kernel exec | `0` | `0:06.11` | `2.85` | `0.51` | `355,376` | `210,280` B total across 5 AArch64 ELFs |
| `728` | `test_startup_process_measure.py -v` (`21/22` ok) | `python3 3.12.3` | `0` | `1:28.57` | `8.71` | `2.94` | `17,728` | — |
| `728` | `startup_process_measure` 10-run `hello_simple` vs `hello_c` | `python3` + `S2` `hello_simple` (`16,264` B) | `0` | `0:00.93` | `0.10` | `0.04` | `13,148` (`1,080` child) | `16,264` B (`hello_simple`), `243,344` B (6 net/mmap/tls bins) |
| `729` | `s2_build_a01_lcg_u32_1m` + `s2_exec_a01_lcg_u32_1m` | `S2` `native llvm stage2` | `0` | `1:31.48` / `0:00.26` | `29.05` / `0.00` | `6.79` / `0.00` | `926,936` / `2,976` | `91,056` B |
| `729` | `s2_build_a10_json_records_10k` + `s2_exec_a10_json_records_10k` | `S2` `native llvm stage2` | `0` | `1:58.85` / `0:00.16` | `33.62` / `0.09` | `11.11` / `0.00` | `1,019,720` / `6,724` | `165,392` B |
| `729` | `s2_build_a11_csr_bfs_100k` + `s2_exec_a11_csr_bfs_100k` | `S2` `native llvm stage2` | `0` | `1:17.72` / `0:00.49` | `26.60` / `0.21` | `6.56` / `0.00` | `927,948` / `9,736` | `117,240` B |
| `729` | `s2_build_a12_alloc_u32_owned_17` + `s2_exec_a12_alloc_u32_owned_17` | `S2` `native llvm stage2` | `0` | `4:11.80` / `0:00.00` | `102.16` / `0.00` | `17.89` / `0.00` | `927,132` / `2,992` | `156,944` B |
| `729` | `s2_build_a16_parallel_reduce_pool` + `s2_exec_a16` (`17 4`) | `S2` `native llvm stage2` | `0` | `2:29.46` / `0:00.00` | `63.92` / `0.00` | `10.76` / `0.00` | `928,380` / `2,984` | `174,024` B |
| `762` | 33-file perf SSpec inventory (`30/33` pass, `smf_group_batch_load` `9/9`) | `SEED` `rust_seed --mode=interpreter` | `30×0`, `3×1` | `11:25.79` sum | `248.10` sum | `28.59` sum | `2,964,152` max | `0` B |

### 5.2 Temporary Storage Accounting & Cleanup Verification

| Batch / Scope | Peak Temporary Storage Before Cleanup (`bytes`) | Post-Cleanup Retained Temp Storage in Worktree & `/tmp` (`bytes`) |
|---|---:|---:|
| Batch A (`63` seed/host runs, logs + scratch) | `3,293,002` B (`~3.14 MiB`) | `0` B |
| Batch B (`S2` SCV snapshot + native caches/binaries) | `652,503,810` B (`577,283,918` B `build/scv` + `75,219,892` B temp artifacts) | `0` B |
| Batch C (`S2` narrowed SCV + `internal:elf` + startup audit) | `341,713,731` B (`314,216,143` B `build/` + `27,497,588` B temp artifacts) | `0` B |
| Committed Repository Delta (`doc/08_tracking/evidence/rel100_w5_stage2_vp_verify_2026-12-31.md`) | — | Single Markdown evidence document (`0` `.sdn`/`.csm`/`src/**` edits, `0` untracked/ignored temp files left in worktree) |
