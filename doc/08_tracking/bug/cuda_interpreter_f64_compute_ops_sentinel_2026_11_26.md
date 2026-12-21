# Tracker index — `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26`

- Status: FIXED (2026-12-09 GB10) — Verified `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --no-default-features interpreter_extern::gpu` (**14/14 PASS**), live `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl` on GB10 CUDA (`rt_cuda_f64_binary_op`, `rt_cuda_f64_sum`, `rt_cuda_f64_minmax`, `rt_cuda_f64_scalar_div`), and `test/01_unit/lib/nogc_sync_mut/gpu/cuda_peer_sffi_spec.spl` (2/2 PASS interpreter & JIT).
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/cuda_interpreter_f64_compute_ops_sentinel_2026_11_26.sdn](db/cuda_interpreter_f64_compute_ops_sentinel_2026_11_26.sdn) (row `7` at release `19ec48dba9b802e8ced802065f6e28b292b7cc94`, exact ID `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26`).
- Source: [src/compiler_rust/compiler/src/interpreter_extern/gpu.rs](../../../src/compiler_rust/compiler/src/interpreter_extern/gpu.rs); historical source line `2171`.
- No exact executable test citation is asserted by this note; original evidence field remains unchanged in the canonical row.
- Related historical evidence: [doc/08_tracking/bug/cuda_gpu_gated_spec_defects_2026-08-09.md](cuda_gpu_gated_spec_defects_2026-08-09.md); shared or explicitly separate record, not an alias or test execution receipt.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## Update 2026-12-19 (Lane G1 Thor re-verification)

- Verified at base `4157005c745` with `SEED_TIP` (`c1f6d40415a5`):
  - `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl`: **1/1 PASS** via early-return (`if rt_cuda_available() == 0: return`), so live hardware `rt_cuda_f64_*` compute ops were not exercised.
  - `test/01_unit/lib/nogc_sync_mut/gpu/cuda_peer_sffi_spec.spl`: **2/2 PASS**.
- Blocker on this host: `nvidia-smi -q` reports `GPU 00000000:01:00.0 NVIDIA Thor ... GPU requires reset` (`rt_cuda_available()=0`, `rt_cuda_init()=100` `CUDA_ERROR_NO_DEVICE`). Shard remains `verification_pending`.

## Update 2026-12-21 (Wave K Lane K3 GB10 live re-verification)

- Verified at base `e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c` with frozen `<tip-seed>` (`sha256: c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`) on healthy NVIDIA GB10 (`rt_cuda_available()=1`, `rt_cuda_init()=0`; Thor blocker does not reproduce on GB10):
  - `test/02_integration/gpu/cuda_f64_compute_ops_ctx_live_spec.spl` (new): **1/1 PASS** (`791ms`, `rc=0`) — all seven `rt_cuda_f64_*` shims (`binary_op`, `sum`, `minmax`, `scalar_div`, `slice_1d`, `sum_axis`, `slice_2d`) dispatch PTX kernels with exact IEEE-754 results when an explicit CUDA context is current.
  - `test/01_unit/lib/nogc_sync_mut/gpu/cuda_peer_sffi_spec.spl`: **2/2 PASS** (`881ms`, `rc=0`).
  - `test/02_integration/gpu/cuda_f64_compute_ops_live_spec.spl`: **0/1 FAIL** (`557ms`, `rc=1`) — `rt_cuda_mem_alloc_fn` (`src/compiler_rust/compiler/src/interpreter_extern/gpu.rs:2302-2325`) and `rt_cuda_memcpy_{htod,dtoh}_fn` do not call `dl_ensure_context(fns)`, returning `-201` (`CUDA_ERROR_INVALID_CONTEXT`) when the spec only calls `rt_cuda_init()`.
- Shard remains `verification_pending` (`refused_contradictory_failure`) pending `dl_ensure_context` / explicit context fix. Evidence: [doc/08_tracking/evidence/wave_k3_p3_web_cuda_vp_2026-12-21.md](../evidence/wave_k3_p3_web_cuda_vp_2026-12-21.md).
