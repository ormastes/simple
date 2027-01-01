# Guard Wiring Wave 5F-112 Audit and Opt-Out Burn-Down (2027-01-01)

- **Bug ID:** `guard_wiring_optout_false_exemptions_2026-08-06` (P2, remains `open`)
- **Branch:** `work/fix-guard-wiring-wave5f112-20261231`
- **Base SHA (`origin/release/1.0.0`):** `d61852c02f8d938e6e650e6c2b72d8beb455b6d9`
- **Verified code SHA:** `ba4cabe66c895143e5b62062d82472f31f2e7eb0`
- **Host:** `linux-x86_64`

## Baseline Findings on `release/1.0.0` (`d61852c02f`)

- `sh scripts/check/check-guard-wiring.shs` exited `1` (`guard_wiring_ok=false`):
  - `guard_total=2303`, `guard_invoked=1158`, `guard_orphaned=1119`
  - `guard_optout_listed=569`, `guard_unwired_baselined=549`, `guard_unwired_new=1`
  - `unwired_guard=check-pr-fast.shs` (orphaned when commit `1b32453c68` retired `.github/workflows/pr-fast-check.yml`)
  - `guard_optout_duplicate=0`, `guard_optout_claim_unbacked=0`, `dead_dispatch_arms=0`, `installed_hooks=3`, `installed_hooks_not_canonical=0`
- `sh test/01_unit/scripts/guard_optout_wave4_batch_test.shs`: 35/35 PASS
- `sh test/01_unit/scripts/guard_optout_fail_closed_test.shs`: 18/18 PASS

## Changes Applied (`ba4cabe66c895143e5b62062d82472f31f2e7eb0`)

### 1. Newly Unwired Guard Wired (1)

| Guard | Invocation in `.github/workflows/repo-hygiene.yml` | Verified Result |
|---|---|---|
| `check-pr-fast.shs` | `run_guard check-pr-fast.shs --selftest` | `rc=0`, `PASS — 35 selftest fixture(s) checked, 0 wrong` (includes V3b/V3c untrusted-head `host.shs` isolation and V8/V9/V10 snapshot binding; no `pull_request_target` workflow reintroduced) |

### 2. Actionable Opt-Outs Removed and Wired (18 total: 6 Full Live + 12 Fast Selftest/Self-Check)

Opt-out count reduced from **569 -> 551** (`guard_invoked`: **1158 -> 1177**, `guard_orphaned`: **1119 -> 1100**, zero stale baseline or opt-out rows).

#### Full Live Portable Guards Wired (6)

| Guard | Invocation | Verified Result | Notes |
|---|---|---|---|
| `check-simpleos-byl-sby-artifacts.shs` | `run_guard check-simpleos-byl-sby-artifacts.shs` | `rc=0`, `STATUS: PASS simpleos-byl-sby-artifacts` | Previously RED on HEAD; `riscv_product.byl` now satisfies all 10 fields and runs `check-riscv-fpga-sidecar-contract.shs --self-test` |
| `check-rv32-nvme-nand-recovery.shs` | `run_guard check-rv32-nvme-nand-recovery.shs` | `rc=0`, `STATUS: PASS rv32-nvme-nand-recovery self-test files=34 checked` | Default `--self-test` hashes 34 RTL files and checks transcript controls; misclassified in 2026-08-06 batch 3 |
| `check-rt-thread-owner-contract.shs` | `run_guard check-rt-thread-owner-contract.shs "$_optout_tmp/rt-thread"` | `rc=0`, `PASS — 2 selfchecks executed (thread owner contract, raw worker arguments), 47 core-C objects linked` | Compiles core-C runtime objects and 2 selfchecks with `clang` (installed in `repo-hygiene.yml`) |
| `check-linux-group-start-ownership.shs` | `run_guard check-linux-group-start-ownership.shs --selftest` and `run_guard check-linux-group-start-ownership.shs` | `rc=0`, selftest 3 fixtures + live `PASS — runtime_linux_group_start_ownership selfcheck verified` | Prior `-Werror` failure resolved; runs cleanly on Linux with `clang` |
| `test-item5-app-vector-receipt-runner.shs` | `run_guard test-item5-app-vector-receipt-runner.shs` | `rc=0`, `PASS parser/staging preflight tests only; no app executed` | Fixed interactive `rm` prompt on `chmod 0555` temp file (`rm` -> `rm -f` at line 54) so TTY runs never hang |
| `check-materializer-cygpath-retry.shs` | `run_guard check-materializer-cygpath-retry.shs` | `rc=0`, `PASS — 3 case(s) checked, cygpath spawn retried at most 3 times` | Pure POSIX shell control over `to_win_path()` |

#### Fast Portable Selftest / Self-Check Gates Wired (12)

Live modes of these 12 guards continue to require their respective Lean/SBY/Stage-4/Windows toolchains; their hermetic offline selftest/self-check entrypoints are now enforced in `repo-hygiene.yml`:

1. `check-riscv-fpga-sidecar-contract.shs --self-test` (`rc=0`, 8 classifier fixtures)
2. `check-riscv-rtl-sby-proof.shs --self-test` (`rc=0`, invalid SBY rejection fixture)
3. `check-riscv-formal-dual-track.shs --self-test` (`rc=0`, BYL/Lean/sidecar/lean negative fixtures)
4. `check-simpleos-critical-formal-proofs.shs --self-test` (`rc=0`, stripped-theorem rejection)
5. `check-simpleos-boundary-formal-proofs.shs --self-test` (`rc=0`, stripped-theorem rejection)
6. `check-simpleos-compiler-language-formal-proofs.shs --self-test` (`rc=0`, stripped-theorem rejection)
7. `check-simpleos-memory-safety-formal-proofs.shs --self-test` (`rc=0`, stripped-theorem rejection)
8. `check-simpleos-storage-formal-proofs.shs --self-test` (`rc=0`, stripped-theorem rejection)
9. `check-simpleos-ui-policy-formal-proofs.shs --self-test` (`rc=0`, stripped-theorem rejection)
10. `check-web-baremetal-size-audit.shs --self-check` (`rc=0`, unprovenanced-binary refusal)
11. `check-windows-scv-inventory-budget.shs --selftest` (`rc=0`, 14 budget fixtures)
12. `check-process-tree-rss.shs --selftest` (`rc=0`, 12 proc-tree fixtures)

### 3. Stale Opt-Out Reasons Corrected (5)

Live re-runs on `release/1.0.0` showed 5 opt-out lines carried stale 2026-08-06 batch-3 or incomplete reasons; each was replaced with its measured dependency:

- `check-gui-wasm-cli-artifact.shs`: `rc=1`, `gui_wasm_cli_simple_bin_status=missing` (requires self-hosted `bin/simple`)
- `check-html-css-sspec-traceability.shs`: `rc=2`, `ERROR — nothing was checked (missing-behavior-evidence)`
- `check-llm-caret-full-parity-plan.shs`: `rc=2`, `STATUS: BLOCKED llm-caret-full-parity-plan (parity source evidence unavailable)`
- `check-vhdl-gen-probes.shs`: `rc=2`, `check-vhdl-gen-probes: runner missing: bin/simple`
- `check-cold-hir-path-diagnostic.shs`: `rc=127`, execs `python` over `scripts/check/lib/check-cold-hir-path-diagnostic.py` (Python gates forbidden until ported to `.spl`/`.shs`)

### 4. Unit Regression Coverage Extended

- Extended `test/01_unit/scripts/guard_optout_wave4_batch_test.shs` with 13 Wave 5F-112 pass-path controls (`35 -> 48` controls, all PASS).

## Post-Fix Verification Results

- `sh scripts/check/check-guard-wiring.shs`:
  - `check-guard-wiring: selftest 51/51 fixtures correct`
  - `guard_total=2303`, `guard_invoked=1177`, `guard_orphaned=1100`, `guard_optout_listed=551`, `guard_unwired_baselined=549`, `guard_unwired_new=0`, `guard_optout_duplicate=0`, `guard_optout_claim_unbacked=0`, `dead_dispatch_arms=0`, `installed_hooks=3`, `installed_hooks_not_canonical=0`, `guard_wiring_ok=true`
  - `rc=0`
- `sh test/01_unit/scripts/guard_optout_wave4_batch_test.shs`: `PASS — 48 Wave 4/5 guard opt-out control(s) checked` (`rc=0`)
- `sh test/01_unit/scripts/guard_optout_fail_closed_test.shs`: `PASS — 18 guard opt-out fail-closed control(s) checked` (`rc=0`)
- Direct TTY run of `sh scripts/check/test-item5-app-vector-receipt-runner.shs`: `rc=0`
- Direct runs of `check-rt-thread-owner-contract.shs`, `check-linux-group-start-ownership.shs`, and the 5 remaining `check-simpleos-*-formal-proofs.shs --self-test` scripts: all `rc=0`

## Remaining Open Debt (Why Bug Stays `open`)

- Live domain-owner RED gates remain opted out (`check-api-arch-guard.shs`, `check-no-dup-bare-struct-names.shs`, `check-dangling-references.shs`, `check-riscv-fpga-simpleos-preflight.shs`, `check-rv32-nvme-host-axi-mmio.shs`, `check-vhdl-golden-match.shs`, `check-llm-strict-blocker-tracker.shs`, `check-llm-caret-full-parity-implementation.shs`, `check-llm-tooling-context-ponytail-*`, `check-html-css-full-rendering-goal-status.shs`, `check-gui-web-2d-platform-*`, `check-simpleos-formal-setup-contract.shs`, `check-simpleos-formal-coverage.shs`).
- `blk_s4_nvme_stage4_selftest_20261222` (admitted deployed Stage-4 `SIMPLE_BINARY` for full NVMe self-test) and 549 frozen baselined unwired guards remain open.
