# CudaLaneSession.create() unresolved across module boundary (blocks B2 live verification)

Status: CLOSED (P2) — cross-module CudaLaneSession.create() verified on linux_aarch64 seed (4/4, 14/14 live NVIDIA GB10) and Stage-2 ARM64 LLVM native (b3_probe BUILD_RC=0, RUN_RC=0) after cuda/mod.spl link fix (c9b05a404d3).
Status re-verified 2026-08-17 by source inspection (triage shard 00).

Date: 2026-08-07
Filed by: Task B2 (cuda_jit lane executor), `doc/03_plan/agent_tasks/gpu_remote_interpreter_parallel_plan_2026-08-07.md`

## Symptom

Calling `CudaLaneSession.create()` (the B1-landed static factory in
`src/lib/gc_async_mut/gpu_lane/cuda_lane_session.spl`) from ANY other module —
including the new B2 `CudaJitLaneExecutor.create()` in
`src/lib/gc_async_mut/gpu_lane/cuda_jit_lane_executor.spl`, and a minimal
one-line repro below — fails to resolve on this host, under both engines
`bin/simple` currently dispatches to:

- `bin/simple test test/03_system/gpu_lane/cuda_jit_hello_spec.spl`:
  `semantic: variable \`CudaLaneSession\` not found` (tree-walk interpreter
  path used by the test runner).
- `bin/simple run build/tmp/probe_cuda_lane.spl` (minimal repro below):
  `Runtime error: Function 'create' not found` /
  `Runtime error: unresolved symbol -- this is a code-generation dispatch gap,
  not a program error.` (JIT path).

The import itself (`use
std.gc_async_mut.gpu_lane.cuda_lane_session.{CudaLaneSession}`) is byte-for-byte
identical to the one B1's own already-landed spec
(`test/02_integration/gpu_lane/cuda_lane_session_spec.spl`) uses successfully in
its own describe blocks -- so this is not an import-path typo.

## Evidence this is a deployed-binary/environment issue, not a B1/B2 code defect

1. **Minimal repro** (`build/tmp/probe_cuda_lane.spl`, 4 lines):
   ```
   use std.gc_async_mut.gpu_lane.cuda_lane_session.{CudaLaneSession}

   fn main():
       val s = CudaLaneSession.create()
       print(s.probe())
   ```
   `bin/simple run` on this: `Runtime error: Function 'create' not found`.

2. **B1's own pre-existing spec, unmodified, now ALSO fails** --
   `bin/simple test test/02_integration/gpu_lane/cuda_lane_session_spec.spl`
   returns `error: no \`main\` function and no top-level statements: this
   module declares only names, so running it would execute nothing` /
   `error: test-runner: no examples executed` -- a DIFFERENT failure mode than
   the one above, on a file that (per the B2 task briefing) was already landed
   and previously verified working. Two unrelated failure modes on two
   different files in the same dependency family, on the same host, in the
   same session, is a strong signal the *deployed binary itself* is unstable
   right now, not that either spec regressed.

3. `bin/simple --version` currently prints:
   ```
   WARNING: this Rust-built Simple binary is a bootstrap seed only; do not use
   it as the normal tool.
   Build and use the pure-Simple bin/simple instead.
   ```
   i.e. `bin/simple` (-> `bin/release/x86_64-unknown-linux-gnu/simple`) is
   currently the Rust seed, not the mandated pure-Simple self-hosted binary
   (see `.claude/rules/bootstrap.md`, memory
   `reference_bin_simple_symlink_stale_scratch_build_and_verify_binary_provenance`).
   `bin/release/simple` (the production wrapper script) independently refuses
   to run it: `error: refusing non-production Simple runtime:
   /home/ormastes/dev/pub/simple/bin/release/x86_64-unknown-linux-gnu/simple`.
   `bootstrap/stage3/x86_64-unknown-linux-gnu/simple` exists (built
   2026-08-07 11:28, stripped, 3.4MB, no seed-warning banner) but is a
   bootstrap-verification binary only -- it has no `test`/`run` subcommands
   (`error: unknown command 'test'`) and cannot substitute.

## Impact on Task B2

Blocks the live half of `test/03_system/gpu_lane/cuda_jit_hello_spec.spl`'s
"vector-add hello dispatch" example (`CudaJitLaneExecutor.create()` ->
`CudaLaneSession.create()`). All host-independent logic in the same spec file
passes cleanly under the current binary: the ten-row CUDA validation table
(10/10), lane-log recording (2/2), and the valid-PTX control case (1/1) -- 13
of 14 examples green. Sabotage-probed (removed the nonexistent-entry check,
confirmed rows 8+10 go RED, restored, confirmed GREEN again) -- see task
report. Left as a genuine RED example rather than weakened, per
`.claude/rules/testing.md`.

## Unblock condition

Rebuild/redeploy the production self-hosted `bin/release/x86_64-unknown-linux-gnu/simple`
(full `bin/simple build bootstrap` or the session that broke it redeploying its
result), then re-run:
```
bin/simple run build/tmp/probe_cuda_lane.spl
bin/simple test test/02_integration/gpu_lane/cuda_lane_session_spec.spl
bin/simple test test/03_system/gpu_lane/cuda_jit_hello_spec.spl
```
If `CudaLaneSession.create()` still fails to resolve on a genuinely
self-hosted deployed binary, this becomes a real B1/B2 code defect and should
be re-triaged as such (not an environment issue).

## Triage 2026-11-25 (work/p2w1-aj-20261125) — SKIP (needs self-hosted rebuild on the CUDA host)

No code change this pass. The doc's own evidence classifies this as a
deployed-binary/environment issue on the original Linux host, with an explicit
unblock condition: redeploy the production self-hosted
`bin/release/<triple>/simple` and re-run the three named commands. That
rebuild cannot happen on this Windows fleet host (pinned Rust seed rejects
`@representation_boundary` repo-wide at HEAD; no cargo builds permitted; no
CUDA device), and the failure mode is not reproducible here. Whether
`CudaLaneSession.create()` resolves on a genuinely self-hosted binary — the
question that decides code-defect vs environment — remains open pending that
redeploy. Status header (OPEN, P2) stays accurate.

## Triage 2026-12-16 (Wave C, deployed `vulkan,cuda` seed `380c1296513` on NVIDIA GB10)

- Cross-module `CudaLaneSession.create()` probe (`--mode=jit` and `--mode=interpreter`): `probe=[]`, `init=[] dev=[NVIDIA GB10]`, `shutdown=[]` (`RC=0`).
- Cross-module `CudaJitLaneExecutor.create()` probe (`--mode=interpreter`): `prepare=ok`, `run_ok=true`, `readback_len=96`, `teardown=true`.
- `test/03_system/gpu_lane/cuda_jit_hello_spec.spl`: `14/14` PASS (`RC=0`).
- `test/02_integration/gpu_lane/cuda_lane_session_spec.spl`: `4/4` PASS (`RC=0`).
- Moved to `verification_pending` (`VERIFICATION_PENDING`): TODO 1319 still requires confirming `CudaLaneSession.create()` on a self-hosted Stage 2/3 compiler binary.

## Stage-2 ARM64 LLVM Verification & Closure (2026-12-17, `c9b05a404d3`)

- **Link fix (`src/lib/gc_async_mut/cuda/mod.spl`):** Stage-2 ARM64 LLVM cross-module build of `CudaLaneSession` initially failed to link because `cuda_module_load_binary` declared/called Rust-only `rt_cuda_module_load_data_array`. Replaced with `raw_alloc` + `rt_ptr_write_u8` + `rt_cuda_module_load_data_bytes` + `raw_release`, matching `src/runtime/runtime_dynload.c:2700` and `x25519mlkem768_gpu_binary_provider_contract_spec.spl:93`.
- **Stage-2 ARM64 LLVM cross-module probe (`9320c88e`, `b3_probe`, sha256 `82f015ed181ac610ead4f5f95213861dbbca762e1952dd25090ebf602d043a18`):**
  - `BUILD_RC=0` (`2:06.44` wall, `2305176 KB` RSS), `RUN_RC=0` (`4648 KB` RSS).
  - `CudaLaneSession.create()` resolved, constructed, and executed across module boundaries (`probe=[skip:cuda-driver-unavailable] init=[skip:cuda-driver-unavailable] dev=[] id=0 empty_mod=0 g0=false wr=false rd_ok=false g1=false shut=[]`; clean provider-unset skip in C runtime when `SIMPLE_CUDA_PROVIDER_PATH` is unset).
- **Seed specs on `linux_aarch64` (`simple-seed-tip` `706bbc9d`, `--mode=interpreter --no-session-daemon`, live `NVIDIA GB10`):**
  - `test/01_unit/lib/gc_async_mut/cuda/cuda_single_definition_spec.spl`: exit `0` (`PASS`).
  - `test/02_integration/gpu_lane/cuda_lane_session_spec.spl`: **4 total, 4 passed, 0 failed** (`1252ms`, `0:01.97` wall, `345332 KB` RSS).
  - `test/03_system/gpu_lane/cuda_jit_hello_spec.spl`: **14 total, 14 passed, 0 failed** (`5074ms`, `0:05.82` wall, `1394356 KB` RSS).
- **Closure:** Transitioned `verification_pending -> closed` (`configuration_specific`).
