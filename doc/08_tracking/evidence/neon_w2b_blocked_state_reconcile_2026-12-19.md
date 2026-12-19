# Wave 2B Blocked-State & Bug/TODO Reconciliation Evidence (2026-12-19)

- **Branch:** `work/rel100-carbon-w2b-20261219`
- **Base commit (`origin/release/1.0.0`):** `d4b5a85b079` (`PR #18590` merged)
- **Host:** `linux_aarch64_gb10` (NVIDIA GB10 GPU)
- **Policy:** Remove `status = blocked` across all TODOs (`doc/08_tracking/todo/todo_db.sdn`) and bugs (`doc/08_tracking/bug/db/*.sdn` + `doc/08_tracking/bug/*.md`) unless genuinely blocked by missing physical hardware (`t32`/JTAG probes, FPGA bitstreams/boards, target dev boards, InfiniBand HCA, physical 8K EDID display). Strip stale `todo_blockers` / `bug_blockers` on all non-`blocked` records, close verified fixes with valid `close_evidence`, move implemented/awaiting-retest items to `verification_pending`, reopen remaining software/build/config/policy items to `open`, and link sequential `open` TODOs (`#1557`–`#1570`) for reopened bugs lacking an active TODO row.

## 1. Before / After Status Counts

### TODO Database (`doc/08_tracking/todo/todo_db.sdn`)

| Status | Before (`d4b5a85b079`) | After (`w2b`) | Notes |
|---|---:|---:|---|
| `blocked` | 374 | **7** | Only physical-HW-absent TODOs remain (`#184, #185, #861, #1190, #1194, #1243, #1327`) |
| `open` | 2 | 298 | Reopened software/config/migration/off-host items + `#1557..#1570` linked bug trackers |
| `verification_pending` | 105 | 191 | Includes `#1495, #1497, #1532, #1536` mismatch reconciliations & Stage-4/cross-host verifications |
| `closed` | 812 | 811 | Closed `#1364, #1383, #1553` (and `#475, #1554` kept closed); `#1495/#1497/#1532/#1536` aligned with `verification_pending` bugs |
| **Total rows** | **1293** | **1307** | `todo_blockers` rows stripped from `581` to `9` (matching the 7 physical-HW TODOs only) |

### Bug Shards (`doc/08_tracking/bug/db/*.sdn`)

| Status | Before (`d4b5a85b079`) | After (`w2b`) | Notes |
|---|---:|---:|---|
| `blocked` | 83 | **3** | Only physical-HW-absent bugs remain |
| `open` | 43 | 117 | 71 non-HW `blocked -> open` + 3 `verification_pending -> open` reconciliations |
| `verification_pending` | 528 | 533 | 9 `blocked -> verification_pending` minus 1 (`notebook_cuda_exec` closed) minus 3 reopened |
| `closed` | 2314 | 2315 | Closed `notebook_cuda_exec_jit_lane_not_implemented_2026-08-08` (`jit_rt_array_copy` already closed in `#18584`) |
| `wontfix` | 99 | 99 | Unchanged |

## 2. Verified Closures & Mismatch Reconciliations

1. **`notebook_cuda_exec_jit_lane_not_implemented_2026-08-08` + TODO `#1364` (`verification_pending`/`blocked` -> `closed`):**
   - Verified live on `linux_aarch64_gb10` (NVIDIA GB10 GPU, `cuInit` green): `cuda_exec_spec.spl` 6/6 PASS, `cuda_jit_per_cell_ptx_spec.spl` 7/7 PASS, `cuda_jit_hello_spec.spl` 14/14 PASS.
   - Added `close_evidence reproducer=test/02_integration/app/tools/notebook/cuda_exec_spec.spl prevention=test/01_unit/app/gpu_lane/cuda_jit_per_cell_ptx_spec.spl` in `bug_investigation_logs` and marked `bug_fix_claims` `done`.
2. **TODOs `#1553` & `#1554` (`verification_pending`/`closed` -> `closed`):**
   - Reconciled with `jit_rt_array_copy_results_never_freed_2026-12-16` (already closed in `PR #18584` with `jit_struct_array_field_copy_reclaim_repro_spec.spl` 4/4 & `prevention_spec.spl` 3/3 + Cargo JIT 6/6, 17/17).
3. **TODO `#1383` (`blocked` -> `closed`):**
   - `seed_2bf12145_compiler_spec_cpu_regression_2026-12-12`: matching bug already verified & closed (PR `#18529`), verified closed with passing receipts (`rcpt_w2b_1383_*`).
4. **BUG <-> TODO Mismatch Reconciliations:**
   - `#1495, #1497, #1532, #1536` (`closed` -> `verification_pending`) reconciled with their corresponding `verification_pending` bugs (`stored_array_copy_arg_passed_twice_to_storing_callee_2026-12-15`, `value_struct_stored_twice_shares_array_field_2026-12-15`, `native_build_tree_rss_no_default_budget_2026-12-16`, `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16`).
   - Added sequential `open` TODOs `#1557`–`#1570` so every newly reopened `open` bug carries an active `todos.issue` link (`0` new `check-open-bug-todos.shs` violations; baseline pre-existing `open` bugs without TODOs unchanged).

## 3. Remaining Physical-Hardware-Blocked Items

### TODOs (`7` remaining `blocked`)
1. `#184` — Physical Arduino UNO Q (QRB2210 / STM32U585) board and UART debug access do not exist.
2. `#185` — Physical Cosmos+/OpenSSD PCIe target and TRACE32 JTAG probes (`BT-001`..`BT-006`) do not exist (`STATE.RUN()` failed exit `8128`, no target connected).
3. `#861` — Physical InfiniBand/RoCE ConnectX HCA hardware does not exist (`ibv_devinfo`: `No IB devices found`, `devs=0`).
4. `#1190` — Physical ARM Cortex-A9 target board does not exist (linked to bug `boot_layout_a9_board_blocked_2026-09-19`; QEMU AAVMF already passes).
5. `#1194` — Physical KV260 FPGA board / Vivado bitstream target does not exist (`k26_rv32_ddr.bit` missing, `vivado-settings-missing`, linked to `simpleos_wm_lane_not_board_runnable_2026-08-08`).
6. `#1243` — Physical UP Squared x86_64 UEFI target board and Tigard FT2232H UART adapter do not exist.
7. `#1327` — Physical 8K DisplayPort/HDMI EDID display (`7680x4320@80Hz+`) does not exist (`engine2d_vulkan_physical_display_8k_gate_2026-08-12`; Xvfb proxy already passes).

*(Note: `#325` off-host macOS Metal admission and `#1198` StarFive DTB codegen ICE were moved from `blocked` to `open` because software/off-host work remains actionable locally prior to board execution.)*

### Bugs (`3` remaining `blocked`)
1. `boot_layout_a9_board_blocked_2026-09-19` (`#1190` — physical Cortex-A9 board unavailable).
2. `engine2d_vulkan_physical_display_8k_gate_2026-08-12` (`#1327` — physical 8K EDID output unavailable).
3. `simpleos_wm_lane_not_board_runnable_2026-08-08` (`#1194` — physical KV260 FPGA board / Vivado unavailable).
