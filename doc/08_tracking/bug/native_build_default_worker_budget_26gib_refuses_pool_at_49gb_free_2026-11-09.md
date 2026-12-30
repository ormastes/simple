# native-build: default per-worker budget (26 GiB) refuses the per-file pool with 49 GB free

- **Status: wait-verify
- **Found:** 2026-11-09, Windows, `C:/dev/p3new/stage2new/stage2_new4.exe native-build src/app/mcp/main.spl` in a clean `origin/main` worktree.

## Observed
```
error: per-file worker pool refused (hir_workers=0 mir_workers=0, need >= 2): not enough free memory
for 2 workers. Free memory=49251808 kB, per-worker budget=27262976 kB (HIR 27262976 kB, MIR 27262976 kB),
need >= 90876587 kB free.
```
The same build with `SIMPLE_HIR_SHARD_WORKER_KB=SIMPLE_MIR_SHARD_WORKER_KB=8000000` was admitted and
reported `[file-worker] measured worker peak commit=1134952 kB (static estimate 8000000 kB)` — the
peak of 1.1 GB came from workers that failed early, so it is NOT a fair need. A successful
entry-closure in-process build of the same entry measured `[mir-shard] measured worker peak
commit=13945208 kB (static estimate 27262976 kB)` — so the real MIR need is ~14 GB, about half the
26 GiB estimate. The defect is the ~2x over-estimate plus the 2-worker floor (2 x 26 GiB / 0.6),
which refuses any host with < ~91 GB free.

## Gap (not yet localized)
`src/app/cli/shard_mem_clamp.spl:240-241` declares `SHARD_{HIR,MIR}_WORKER_KB_V1 = 9000000`, yet the
refusal prints 27262976 kB (exactly 26 GiB). Whatever raises 9000000 to 26 GiB in
`shard_worker_budget_kb` / `shard_worker_estimate_kib_v1` (or the `shard_mem_clamp` worker
estimate) is the site to fix; it was not traced in this pass. The refusal message itself is correct
and names the override knobs.

## Repro
Run the command above on a host with < ~91 GB free and no `SIMPLE_*_SHARD_WORKER_KB` set.

## Fix (2026-11-15, verification-pending)
Root cause: `file_worker_pool_mir_budget_kb_v1(modules, scale=true)` (per-file pool) priced each
worker at the closure-scaled MIR SHARD price (`file_worker_pool_mir_price_kb_v1`, 26 GiB ceiling for
a ~3000-module closure). A per-file worker never holds the whole-program HIR; its measured peak is
5.04-5.65 GiB. The pool now prices MIR at `FILE_WORKER_POOL_PER_FILE_WORKER_KB_V1`
(= `SHARD_HIR_WORKER_KB_V1`, 9 GB) via `file_worker_pool_mir_default_price_kb_v1(modules, per_file)`;
the MIR shard path keeps the closure price. 72 GB free -> 60% = 43.2 GB / 9 GB = 4 workers (was 1).
Specs: `test/01_unit/app/cli/file_worker_pool_per_file_price_spec.spl` (4/4 GREEN, RED before),
`test/01_unit/app/cli/file_worker_pool_host_key_price_spec.spl` (4/4 GREEN), and
`test/01_unit/app/cli/native_build_49gb_pool_admission_spec.spl` (4/4 GREEN, pins `49251808` kB
free commit through `shard_mem_clamp` + `file_worker_pool_refusal` admitting 3–4 workers).
Waiting for live native verification (`native-build src/app/mcp/main.spl`) on a < 91 GB host without the `SIMPLE_*_SHARD_WORKER_KB` workaround.


## Update 2026-11-29

Re-verified all unit specs on Linux (`SIMPLE_LIB=src bin/simple test ... --mode=interpreter`):
- `test/01_unit/app/cli/file_worker_pool_per_file_price_spec.spl`: `4/4` passed
- `test/01_unit/app/cli/file_worker_pool_host_key_price_spec.spl`: `4/4` passed
- `test/01_unit/app/cli/native_build_49gb_pool_admission_spec.spl`: `4/4` passed
- `test/01_unit/app/cli/shard_mem_clamp_spec.spl`: `40/40` passed
- `test/01_unit/app/cli/shard_budget_clamp_fallback_spec.spl`: `7/7` passed
- `test/01_unit/app/cli/p3_shard_admission_diag_spec.spl`: `4/4` passed
- `test/01_unit/app/cli/mir_shard_budget_admission_spec.spl`: `2/2` passed

Live `native-build src/app/mcp/main.spl` CLI verification still requires a compiled self-hosted binary (interpreted `src/app/cli/native_build_main.spl` timed out at 90s during inventory decode under the Rust seed). Status remains `fix-implemented-verification-pending` in `doc/08_tracking/bug/db/native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09.sdn`.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `native_build_49gb_pool_admission_spec.spl` 4/4 PASS and `file_worker_pool_per_file_price_spec.spl` 4/4 PASS; awaits live compiled self-hosted `native-build src/app/mcp/main.spl` CLI verification.

## 2026-12-22 ARM64 Linux verification (`lane-vp-5`)

- **Status:** `wait-verify` (HELD — `verification_pending`)
- native_build_49gb_pool_admission_spec.spl 4/4 PASS (pre-merge, identical src/test); awaits live compiled self-hosted native-build src/app/mcp/main.spl CLI run on a < 91 GB host.
- **Evidence:** [doc/08_tracking/evidence/vp_close_wave1_lane5_2026-12-22.md](../evidence/vp_close_wave1_lane5_2026-12-22.md)
