# Linux `x86_64` Verification — `starfive_check_deployed_simple_segv_2026-08-15` (Carbon Lane X2, 2026-12-27)

- **Bug ID:** `starfive_check_deployed_simple_segv_2026-08-15`
- **Lane:** Carbon Lane X2 (`work/rel100-x86-x2-starfive-check-20261227`)
- **Worktree Source Revision (`HEAD`):** `7ee15a9dc13ed409dfabe4ec678a25c9cb26eff1` (`origin/release/1.0.0`, contains `75268f7c57823e44e3797a07da30abb0b0e3b76c`)
- **Host Environment:** `Linux amd-amd-128gb x86_64` (`environment_id: linux_x86_64`, 32 vCPUs, 61 GiB RAM, `clang-23`, `lld`)
- **Verdict:** **HELD `verification_pending`** — `simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl` (plus all 9 additional StarFive `.spl` implementation files) exits `0` (`OK`, zero signal/segfault) on the highest-phase published `linux-x86_64` pure-Simple full CLI (`sdk-1.0.0-rc.1`, `PHASE=2`) and newest phase-ladder compiler (`rc-1.0.0-rc.87`, `PHASE=1`), and both reproducer/prevention specs pass, **but** `crit_l9_check_ramfs` strictly requires `route_ref: "os=linux;arch=x86_64;stage=stage4"` (`policy: specific_env`) and **no Stage-4 (`PHASE=4`) `linux-x86_64` full CLI exists yet on GitHub Releases or locally**.

---

## 1. Published & Local `linux-x86_64` Compiler Inventory Audit

All recent GitHub Releases on `ormastes/simple` (published after `75268f7c578` landed on `2026-12-23`) and local host deployment paths were audited:

| Source / Tag | `linux-x86_64` Asset | Source Revision | Contains `75268f7c578`? | `PHASE` / Stage | Executable SHA-256 | Notes |
|---|---|---|---|---|---|---|
| `sdk-1.0.0-rc.1` | `simple-sdk-1.0.0-rc.1-linux-x86_64.spk` (`9579f205eb5deac842293b90ed415f781986fb75d8c9014d32d2090165ae7a27`) | `326a168f67b38ac11a5b5b9ad43e13166c20d829` | **Yes** | **`PHASE=2`** (`phase: 2` in `SDK_INVENTORY.sdn`) | `bin/simple`: `fa317e180042d8f550bc189d8f6156f3982235279117d6a22e6e6f47f13340bd`<br>`bin/simple-runtime`: `88362a0dfec5d06df925bb4969e0f0a9960f198fcaeae3c42c639c1c133109cd` | **Highest-phase published pure-Simple `linux-x86_64` full CLI** (includes `simple`, `simple_build_runner`, `simple_test_runner`, `simple_lint`, `spm`). Not Stage 4. |
| `rc-1.0.0-rc.87` | `simple-bootstrap-1.0.0-rc.87-linux-x86_64.spk` (`081498a4f4fd6daa4c945f5c933a6969653ec55eb86abc00de298ba019cb14e9`) | `a06e0787acb8e4ac1488c6336d91e64b6d54caf5` | **Yes** | **`PHASE=1`** (`highest_phase: 1`, `handoff_rung: 2`) | `bin/simple`: `8a2f63868a1690926265d9ba2e2363e33e92aeceae5a81f45b25572589b8b618`<br>`bin/simple-runtime`: `55e1303c464c2fba48e42ff93d42c61c0e8c6be304ea3d6ad8e024b710bbd55c` | Seed-built pure-Simple bootstrap/CLI compiler (`ESSENTIALS`: `simple_cli=not-built: phase 1 is below 3`). |
| `rc-1.0.0-rc.88` | None (`darwin-arm64` only) | `8964950abd3cde514a4822979cf994fb26f211b8` | Yes | N/A | N/A | No `linux-x86_64` asset. |
| `rc-1.0.0-rc.86` .. `rc-1.0.0-rc.82` | `simple-bootstrap-1.0.0-rc.{86..82}-linux-x86_64.spk` | `4c7b648b..` .. `242247af..` | `rc.83`–`rc.86`: Yes | **`PHASE=1`** (`highest_phase: 1`) | Verified via `phase-ladder-release.sdn` | Every `phase-ladder-release.sdn` manifest records `highest_phase: 1` for `linux-x86_64`; `deploy-gh-rc-local.shs` skips all `PHASE < 4` archives. |
| `tools-1.0.0-rc.86` | `simple-tools-1.0.0-rc.86-linux-x86_64.tar.gz` | `4c7b648b53d18a2c19e631a76b28204191ebf08c` | Yes | Tools bundle | N/A (no `bin/simple`) | Ships `simple_lint`, `simple_mcp_server`, `simple_lsp_mcp_server`, `sj`, `cmm_lsp`, `serial_mcp`, `t32_*`; no `simple` compiler CLI. |
| Local `bin/release/x86_64-unknown-linux-gnu/` | `GH_RC_DEPLOY.sdn` | N/A | N/A | `simple: missing` | N/A | `deploy-gh-rc-local.shs` recorded `simple, missing` because no `PHASE=4` `linux-x86_64` RC exists. |
| Local `bin/local/simple` | `/home/yoon/dev/simple/bin/local/simple` | `d1e8b743b91300f443751b74a98d540dbdcdfd9c` | N/A (Rust seed) | Rust bootstrap seed | `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1` | Prints `WARNING: this Rust-built Simple binary is a bootstrap seed only`; used only for `--mode=interpreter` unit-spec cross-check. |

### Local Stage-4 Build Feasibility Check
- Climbing from `PHASE=2` (`sdk-1.0.0-rc.1`) to an admitted `Stage 4` (`PHASE=4`) full CLI requires two full ~800-module self-hosted compiler+app+lib generations (`P2 -> P3 -> P4` under `file -> obj` / `SIMPLE_FILE_WORKERS=1`, plus Stage-2/Stage-3 admission receipts for `resume-stage4-from-admitted.sh`).
- On this `linux_x86_64` host, a single self-hosted compiler generation exceeded 20 minutes (`doc/08_tracking/evidence/bootstrap_verification_x86_64_2026-12-26.md`), and an unadmitted single-hop self-compile (`SELF`) was already judged insufficient to satisfy `stage=stage4` (`bug_investigation_logs` line 4). Per Tracking v2 §9 honesty rules, `PHASE=1`/`PHASE=2` evidence is recorded as `phase1`/`phase2` and **never** mislabeled as `stage4`.

---

## 2. Sequential `linux_x86_64` Verification Runs (`SIMPLE_FILE_WORKERS=1`)

All compiler checks and specs were executed sequentially (`SIMPLE_FILE_WORKERS=1`, one compiler invocation at a time) inside `/home/yoon/dev/wt-rel100-x86-x2` at `7ee15a9dc13ed409dfabe4ec678a25c9cb26eff1`:

| # | Binary (`PHASE`) | Command | Exit Code | Wall Time | Verdict / Output Summary |
|---:|---|---|---:|---:|---|
| 1 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=$PWD/src simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl` | **`0`** | `17.161s` | `OK` — `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))` (zero signal/segfault) |
| 2 | `rc-1.0.0-rc.87` (`PHASE=1`) | `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=$PWD/src simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl` | **`0`** | `9.518s` | `OK` — `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))` (zero signal/segfault) |
| 3 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `SIMPLE_LIB=$PWD/src simple check` across all **10** `ramfs.spl` + StarFive `.spl` files (`ramfs.spl`, `starfive_root.spl`, `starfive_dtb_policy.spl`, `console.spl`, `entry.spl`, `nvme_probe.spl`, `nvme_storage.spl`, `pcie_host.spl`, `pcie_init.spl`, `vfs.spl`) | **`0`** | `150.8s` | `OK` — `✓ Semantic check passed with complete syntax and semantic coverage (10 file(s))` (zero signal/segfault) |
| 4 | `rc-1.0.0-rc.87` (`PHASE=1`) | `SIMPLE_LIB=$PWD/src simple check ramfs.spl starfive_dtb_policy.spl starfive_root.spl` | **`0`** | `33.1s` | `OK` — `✓ Semantic check passed with complete syntax and semantic coverage (3 file(s))` |
| 5 | `sdk-1.0.0-rc.1` & `rc-1.0.0-rc.87` | `SIMPLE_BUILD_COMPILER=<bin> sh scripts/lib/simple-compiler-select.shs --root $PWD` | **`0`** / **`0`** | `< 10s` | Both pass non-seed identity + positive `check` `rc == 0` capability gate (`reproducible_by` script). |
| 6 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=$PWD/src simple run test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` | **`0`** | `1m25.059s` | **4/4 PASS** (`Results: 4 total, 4 passed, 0 failed`) — executes live `RamFsDriver` array-literal/enum paths + checks 75268f7c578, scalar HIR metadata copy, wrapper guard, and compiler-select rules. |
| 7 | `rc-1.0.0-rc.87` (`PHASE=1`) | `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=$PWD/src simple run test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` | **`0`** | `52.460s` | **4/4 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0`). |
| 8 | `sdk-1.0.0-rc.1` (`PHASE=2`) | `simple_test_runner --no-session-daemon test/01_unit/compiler/scalar_metadata_copy_spec.spl` | **`0`** | `83.6s` | **2/2 PASS** (`scalar_metadata_copy_spec.spl`). *(Note: `sdk-1.0.0-rc.1` predates the bare-`expect` parser fix landed after `326a168f67`, so `compile_delegation_wrapper_loop_spec.spl` line 34 `expect condition == true` requires a newer parser or interpreter mode.)* |
| 9 | `bin/local/simple` (interpreter) | `SIMPLE_LIB=$PWD/src simple test --mode=interpreter test/01_unit/compiler/driver/compile_delegation_wrapper_loop_spec.spl` | **`0`** | `3.157s` | **9/9 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=9 executed=9 passed=9 failed=0`). |
| 10 | `bin/local/simple` (interpreter) | `SIMPLE_LIB=$PWD/src simple test --mode=interpreter test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` | **`0`** | `0.683s` | **4/4 PASS** (`SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0`). |

---

## 3. Closure Readiness & Remaining Stage-4 Gate

- **Prepared `close_evidence` pair (both in-tree and green):**
  - `reproducer=test/01_unit/compiler/driver/compile_delegation_wrapper_loop_spec.spl` (9/9 PASS)
  - `prevention=test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` (4/4 PASS on pure-Simple `PHASE=2` `sdk-1.0.0-rc.1`, `PHASE=1` `rc-1.0.0-rc.87`, and `--mode=interpreter`)
- **Schema fix applied in `starfive_check_deployed_simple_segv_2026-08-15.sdn`:** Added matching `bug_scope_selectors` group `"os=linux;arch=x86_64;stage=stage4"` (`host_os=linux`, `host_arch=x86_64`, `stage=stage4`) so `crit_l9_check_ramfs`'s `route_ref` resolves cleanly under `tracking_policy_v2.spl` and `scripts/check/check-bug-close-evidence.shs`, alongside `linux_x86_64_phase2` and `linux_x86_64_interp` passing receipts.
- **Single remaining step to close:** Once a genuine `linux-x86_64` Stage-4 (`PHASE=4`) full CLI is published or admitted on `release/1.0.0`, run `simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl` (`RC=0`, zero signal), record the `stage4` receipt for `crit_l9_check_ramfs`, clear `blk_l9_x86_64_full_cli`, and flip `status` to `closed`.
