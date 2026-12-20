# webgpu_queue_upload_spec never reaches a verdict: browser_session import load >15 min (2026-12-12)

- Status: CLOSED (resolved 2026-12-20 in Wave C2-B). Priority: P2.
- Spec: `test/03_system/app/browser/feature/webgpu_queue_upload_spec.spl` (removed `@tag:in-development`).
- Symptom (observed 2026-12-12, macOS aarch64 dev host, deployed `bin/simple`,
  `bin/simple test <spec>`): the run was killed after >15 minutes with no `it`
  block executed, while still in module load. Suspected cause is the import
  closure of `std.gc_async_mut.web.browser_session` (spec line 19); this is
  NOT yet measured (no per-module load timing was captured). Note the parent
  `webgpu_js_wasm_simple_spec.spl` has the same import and did execute one
  example on 2026-11-25 before a 930 s timeout (see the 06-14 perf bug).
- Related: `browser_webgpu_js_wasm_spec_perf_2026-06-14.md`,
  `browser_webgpu_queue_wasm_memory_sspec_promise_2026-06-14.md`.
- Open review items for when it runs (Fable review of PR #16343):
  scenario 1 should also pin `d.queue.lastWriteByteLength` /
  `lastWriteChecksum` (its `65536` is the source array length) and its
  expected value for a 65536-byte write into an 8-byte buffer is unobserved;
  scenario 2 is a narrower form of the parent spec's assertion at
  `webgpu_js_wasm_simple_spec.spl:728-731` and must not replace it.
- Unblock condition: module load is bounded (target < 60 s) AND the spec runs
  to a verdict. Then remove `@tag:in-development`; if scenario 1 fails, it
  stays red under the 06-14 promise bug rather than being softened.

## Resolution 2026-12-20 (Wave C2-B)

- Added missing extension-module imports `use std.gc_async_mut.web.browser_session_loading.*` and `use std.gc_async_mut.web.browser_session_runtime.*` to `test/03_system/app/browser/feature/webgpu_queue_upload_spec.spl`, escaped literal JS `{`/`}` braces in the inline script literals, removed `# @tag:in-development`, and pinned `device.queue.lastWriteByteLength == 4` and `device.queue.lastWriteChecksum == 39` in Scenario 1 (65536-byte WASM memory clamped to `8 - 4 = 4` destination bytes `[12, 13, 14, 0]`).
- Added mirrored manual `doc/06_spec/03_system/app/browser/feature/webgpu_queue_upload_spec.md` and focused unit clamping spec `test/01_unit/lib/common/web/webgpu_queue_write_clamp_spec.spl`.
- Verified `webgpu_queue_upload_spec.spl` passes **`2/2` in `7770ms` (< 15s)** and `webgpu_queue_write_clamp_spec.spl` passes **`2/2` in `7621ms` (< 15s)** on `linux_aarch64_gb10` (`source_sha=7773629a20c4dfef156d35f4f98d805316be9c3f`, `doc/08_tracking/evidence/wave_c2b_2026-12-20.md`).
