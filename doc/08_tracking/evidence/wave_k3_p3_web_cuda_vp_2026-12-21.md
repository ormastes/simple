# Wave K Lane K3 — P3 Web Render / Live GB10 CUDA / NVMe Rel-Health Verification Evidence

- **Date:** `2026-12-21`
- **Session ID:** `wave-k3-p3-web-cuda-vp`
- **Branch:** `work/rel100-carbon-wave-k3-p3-web-cuda-vp-20261221`
- **Base Commit (`source_sha`):** `e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`
- **Environment:** `linux_aarch64` (NVIDIA GB10 GPU, `/dev/shm` at 93% / 4.4G free)
- **Frozen Seed Snapshot (`<tip-seed>`):** `sha256: c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e` (zero `cargo` runs; zero Rust source edits)

---

## Summary Dispositions

| # | Bug ID | Priority | Disposition | Policy Verdict | Live Evidence Summary |
|---|---|---|---|---|---|
| 1 | `web_render_button_huge_font_label_5px_low_2026-11-28` | P3 | **CLOSED (`fixed`)** | `allowed_common_global` | Reproducer `form_control_sizing_label_chrome159_spec.spl`: `7/7 PASS` (`89,793ms`, `rc=0`, including AC-7 200px/100px huge-font button label/box rows vs Chrome 159). New prevention spec `form_control_huge_font_line_height_prevention_spec.spl`: `3/3 PASS` (`2,466ms`, `rc=0`). |
| 2 | `web_render_button_overflow_label_start_aligned_2026-11-29` | P3 | **HELD (`verification_pending`)** | `refused_contradictory_failure` | No `.md` doc (`.sdn` only). `button_input_percent_width_chrome159_spec.spl`: `4/4 PASS` (`32,563ms`, `rc=0`). `form_control_followups_chrome159_spec.spl`: `4/5` (`44,360ms`, `rc=1`) — `AC-2`/`AC-3`/`AC-4`/`AC-5` PASS, `AC-1` FAIL (`k=4 submit 14px: rows 310..348` vs `Chrome rows 310..349`). |
| 3 | `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26` | P3 | **HELD (`verification_pending`)** | `refused_contradictory_failure` | Live GB10 GPU is healthy (`rt_cuda_available()=1`, `rt_cuda_init()=0`; prior Thor blocker does not reproduce on GB10). New live spec `cuda_f64_compute_ops_ctx_live_spec.spl`: `1/1 PASS` (`791ms`, `rc=0`, all 7 `rt_cuda_f64_*` ops dispatch PTX kernels cleanly with explicit CUDA context). `cuda_peer_sffi_spec.spl`: `2/2 PASS` (`881ms`, `rc=0`). **FAIL:** cited `cuda_f64_compute_ops_live_spec.spl` fails standalone (`0/1`, `557ms`, `rc=1`) because `rt_cuda_mem_alloc_fn` (`gpu.rs:2302-2325`) and `rt_cuda_memcpy_{htod,dtoh}_fn` do not call `dl_ensure_context(fns)`, returning `-201` (`CUDA_ERROR_INVALID_CONTEXT`) when the caller only invokes `rt_cuda_init()`. |
| 4 | `rel_health_rber_and_corrected_events_blind_to_ladder_recoveries_2026-09-01` | P3 | **CLOSED (`fixed`)** | `allowed_common_global` | `fw/fil.spl` (`Fil.read_with_ladder`) tracks `worst_corrected` and `rel_health_rber`'s docstring documents the convention. Direct runs: `fw/rel_health_check.spl` prints `REL HEALTH OK` (`0.20s`, `rc=0`); `fw/nvme_emu_recovery_check.spl` prints `NVME EMU RECOVERY OK` (`4.71s`, `rc=0` default JIT; `10.04s` timeout under `SIMPLE_EXECUTION_MODE=interpreter`). Two new CU-015 specs pass live: `rel_health_ladder_recovery_repro_spec.spl` (`1/1 PASS`, `1,524ms`, `rc=0`) and `rel_health_sink_contract_spec.spl` (`2/2 PASS`, `4,832ms`, `rc=0`). |

**Totals:** `2` CLOSED (`fixed`), `2` HELD (`verification_pending`).

---

## Detailed Verification Results

### 1. `web_render_button_huge_font_label_5px_low_2026-11-28` — CLOSED (`fixed`)

- **Command (interpreter, `<tip-seed>`, `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`):**
  - `timeout 165 <tip-seed> test test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl --mode=interpreter --no-session-daemon`
    - Result: `Passed: 7, Failed: 0, Results: 7 total, 7 passed, 0 failed`, `Duration: 89793ms`, `RC=0`.
    - Note: earlier Thor/G2 runs timed out at 50s/600s; on this host with `<tip-seed>` all 7 examples including AC-7 (200px & 100px huge-font button box and label ink rows vs Chrome 159) completed and passed.
  - `timeout 90 <tip-seed> test test/01_unit/browser_engine/form_control_huge_font_line_height_prevention_spec.spl --mode=interpreter --no-session-daemon` (new prevention spec)
    - Result: `Passed: 3, Failed: 0, Results: 3 total, 3 passed, 0 failed`, `Duration: 2424ms`, `RC=0`.
    - Verifies `apply_authored_style_metadata` (`simple_web_html_layout_renderer_declarations.spl:1660-1661`): default `<button>` retains `FORM_CONTROL_UA_LINE_HEIGHT_RATIO` (`-12`), `<button style="font-size:200px">` and `<button style="font-size:100px">` resolve to `0` when `browser_host_has_measured_face_set()` is `true` and retain `FORM_CONTROL_UA_LINE_HEIGHT_RATIO` when `false`, and `<button style="font-size:200px;line-height:1.2">` preserves the explicit author ratio.
- **CU-015 close evidence:**
  - Reproducer: `test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl` (`7/7 PASS`).
  - Prevention: `test/01_unit/browser_engine/form_control_huge_font_line_height_prevention_spec.spl` (`3/3 PASS`).
- **New receipts:** `rcpt_k3_b1_sizing_label_20261221` (interpreter, 7), `rcpt_k3_b1_lh_prevention_20261221` (interpreter, 3).

### 2. `web_render_button_overflow_label_start_aligned_2026-11-29` — HELD (`verification_pending`)

- **Document rule:** No `.md` file exists; only the `.sdn` shard was updated.
- **Commands (interpreter, `<tip-seed>`, `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`):**
  - `timeout 165 <tip-seed> test test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl --mode=interpreter --no-session-daemon`
    - Result: `Passed: 4, Failed: 0, Results: 4 total, 4 passed, 0 failed`, `Duration: 32563ms`, `RC=0`.
  - `timeout 165 <tip-seed> test test/01_unit/browser_engine/form_control_followups_chrome159_spec.spl --mode=interpreter --no-session-daemon`
    - Result: `Passed: 4, Failed: 1, Results: 5 total, 4 passed, 1 failed`, `Duration: 44360ms`, `RC=1`.
    - Exact output:
      ```
      k=4 submit 14px: rows 310..348
      k=4 submit 14px: Chrome rows 310..349
        ✗ AC-1: an author-sized submit label sits on Chrome's row, at device scale 1 and 4
        ✓ AC-2: a padding-floored button starts its overflowing label at the content edge, in a flex row and a block line, at device scale 1 and 4
        ✓ AC-3: an input button with a 0 px content box still paints its label into the padding, at device scale 1 and 4
        ✓ AC-4: a button label wider than its content box is start-aligned, not centred, at device scale 1 and 4
        ✓ AC-5: a percent-width button or input button centres its label on its exact width, in a block line and a flex row, at device scale 1 and 4
      ```
- **Why HELD:** `AC-2` and `AC-4` (the overflow start-alignment checks) pass, matching Lane G2, but the cited spec `form_control_followups_chrome159_spec.spl` still fails `AC-1` by 1 device row at `k=4` (`rows 310..348` vs `Chrome rows 310..349`). Held honestly at `verification_pending` per Tracking v2 §9.
- **New receipts:** `rcpt_k3_b2_percent_width_20261221` (pass, interpreter, 4), `rcpt_k3_b2_followups_20261221` (fail, interpreter, 5).
- **New blocker:** `blk_k3_b2_followups_ac1_row_off_by_one`.

### 3. `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26` — HELD (`verification_pending`)

- **Host GPU status:**
  - `nvidia-smi --query-gpu=name,memory.used,memory.total,utilization.gpu --format=csv,noheader`: `NVIDIA GB10, [N/A], [N/A], 0 %`.
  - `df -h /dev/shm`: `tmpfs 61G 57G 4.4G 93% /dev/shm`.
  - Live probe confirmed `rt_cuda_available()=1`, `rt_cuda_init()=0` (healthy GB10; the earlier Thor blocker `blk_thor_gpu_reset_20261219` does NOT reproduce on GB10).
- **Live spec and probe results (`<tip-seed>`, `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`):**
  - `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl` (`--mode=interpreter --no-session-daemon`): **`0/1 FAIL` (`Duration: 557ms`, `RC=1`)**.
    - Root cause diagnosed with live probe (no explicit context):
      ```
      rt_cuda_available=1
      rt_cuda_init=0
      alloc d_a=-201 d_b=-201 d_out=-201
      h2d=-201,-201
      binary_op_rc=-1 d2h=-201 vals=0.0,0.0,0.0
      sum_rc=-1 val=0.0
      minmax_rc=-1,-1 vals=0.0,0.0
      scalar_div_rc=-1 d2h=-201 vals=0.0,0.0,0.0
      ```
    - In `src/compiler_rust/compiler/src/interpreter_extern/gpu.rs`, `rt_cuda_mem_alloc_fn` (lines `2302-2325`) and `rt_cuda_memcpy_htod_fn` (lines `2345-2361`) do not call `dl_ensure_context(fns)`, while `rt_cuda_init_fn` (lines `1427-1440`) only calls `cuInit(0)`. When `cuda_f64_compute_ops_live_spec.spl` runs standalone without calling `rt_cuda_ctx_create`/`rt_cuda_ctx_set_current`, `cuMemAlloc` returns `-201` (`CUDA_ERROR_INVALID_CONTEXT`).
  - `test/01_unit/lib/nogc_sync_mut/gpu/cuda_peer_sffi_spec.spl` (`--mode=interpreter --no-session-daemon`): **`2/2 PASS` (`Duration: 881ms`, `RC=0`)** (creates and binds an explicit CUDA context).
  - Direct live GB10 probes with explicit context (`rt_cuda_ctx_create` + `rt_cuda_ctx_set_current`) AND new lane-unique spec `test/02_integration/gpu/cuda_f64_compute_ops_ctx_live_spec.spl` (`--mode=interpreter --no-session-daemon`, `environment_id=linux_aarch64_gb10_cuda`, guards device ops/frees on `d_* > 0`): **`1/1 PASS` (`Duration: 731ms`, `RC=0`)** — ALL **7** `rt_cuda_f64_*` interpreter shims executed real PTX kernels via dlopen driver with zero `-3` sentinel and exact IEEE-754 results:
    - `rt_cuda_f64_binary_op` (add): `rc=0`, `[4.5, 8.0, 1.0]`
    - `rt_cuda_f64_sum`: `rc=0`, `6.0`
    - `rt_cuda_f64_minmax`: `rc=0`, min `-3.0`, max `6.0`
    - `rt_cuda_f64_scalar_div` (by `3.0`): `rc=0`, `[1.0, 2.0, -1.0]`
    - `rt_cuda_f64_slice_1d` (`start=1, step=2, n=3`): `rc=0`, `[2.0, 4.0, 6.0]`
    - `rt_cuda_f64_sum_axis` (`2x3, axis=1`): `rc=0`, `[6.0, 15.0]`
    - `rt_cuda_f64_slice_2d` (`cols=3, r=0..2, c=1..3`): `rc=0`, `[2.0, 3.0, 5.0, 6.0]`
- **Why HELD:** Although the original `-3` not-compiled-in sentinel defect is confirmed fixed on all 7 `rt_cuda_f64_*` shims under an explicit CUDA context on live GB10, the bug's cited standalone reproducer `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl` fails (`0/1`, `d_a=-201 CUDA_ERROR_INVALID_CONTEXT`). Held honestly at `verification_pending` pending `dl_ensure_context` in `rt_cuda_mem_alloc_fn` / `rt_cuda_memcpy_*_fn` (or explicit context creation in `cuda_f64_compute_ops_live_spec.spl`).
- **New receipts:** `rcpt_k3_b3_live_spec_20261221` (fail, interpreter, 1), `rcpt_k3_b3_peer_sffi_20261221` (pass, interpreter, 2, `linux_aarch64_gb10_cuda`), `rcpt_k3_b3_ctx_all7_20261221` (pass, interpreter, 1, `linux_aarch64_gb10_cuda`).
- **Blockers:** historical `blk_thor_gpu_reset_20261219` preserved (Thor-specific); added `blk_k3_cuda_live_spec_invalid_context_20261221`.

### 4. `rel_health_rber_and_corrected_events_blind_to_ladder_recoveries_2026-09-01` — CLOSED (`fixed`)

- **Source & docstring inspection:**
  - `examples/09_embedded/simpleos_nvme_fw/fw/fil.spl:260-292` (`Fil.read_with_ladder`) initializes `worst_corrected` from the offset-0 sense, updates it on every retry rung, and returns `worst_corrected` on both success exits (`rel_act_accept`, `rel_act_calibrate`).
  - `examples/09_embedded/simpleos_nvme_fw/fw/rel_health.spl:103-109` (`rel_health_rber` docstring) documents the `worst_corrected` convention.
- **Direct `<tip-seed>` runs (`SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`):**
  - `rel_health_check.spl`: `REL HEALTH OK` (`0.20s`, `rc=0`).
  - `nvme_emu_recovery_check.spl` (default JIT): `NVME EMU RECOVERY OK` (`4.71s`, `rc=0`).
  - `nvme_emu_recovery_check.spl` (`SIMPLE_EXECUTION_MODE=interpreter`): `error: example timed out after 10s` (`10.04s`, `rc=1`).
  - Sibling wear=6000/1d ladder recovery probe:
    ```
    BEFORE blk=0 reads=1 sum=0 events=0 rber=0
    AFTER st=0 data=1 raw_code=2 cal=-24 depth=1 reads=2 sum=2 events=1 rber=1000000
    ```
- **CU-015 specs on `<tip-seed>` (`--mode=interpreter --no-session-daemon`, using `std.spec.engine_probe.run_under_engine`):**
  - Reproducer (new): `test/03_system/app/nvme_firmware/rel_health_ladder_recovery_repro_spec.spl` — `Passed: 1, Failed: 0, Results: 1 total, 1 passed, 0 failed`, `Duration: 1524ms`, `RC=0` (runs wear=6000/1d ladder recovery probe under `jit`, verifies `BEFORE reads=1 sum=0 events=0 rber=0`, `AFTER st=0 data=1 raw_code=2 cal=-24 depth=1 reads=2 sum=2 events=1 rber=1000000`, `LADDER_RECOVERY_HEALTH_OK`, cleans temp dir via `dir_remove_all` before assertions).
  - Prevention/Contract (new): `test/03_system/app/nvme_firmware/rel_health_sink_contract_spec.spl` — `Passed: 2, Failed: 0, Results: 2 total, 2 passed, 0 failed`, `Duration: 4832ms`, `RC=0` (verifies `rel_health_check.spl` under `interpreter` -> `REL HEALTH OK` and `nvme_emu_recovery_check.spl` under `jit` -> `NVME EMU RECOVERY OK`).
- **CU-015 close evidence:**
  - Reproducer: `test/03_system/app/nvme_firmware/rel_health_ladder_recovery_repro_spec.spl` (`1/1 PASS`).
  - Prevention: `test/03_system/app/nvme_firmware/rel_health_sink_contract_spec.spl` (`2/2 PASS`).
- **New receipts:** `rcpt_k3_b4_ladder_repro_20261221` (jit/cranelift, 1), `rcpt_k3_b4_sink_contract_20261221` (interpreter, 1), `rcpt_k3_b4_recovery_contract_20261221` (jit/cranelift, 1).
