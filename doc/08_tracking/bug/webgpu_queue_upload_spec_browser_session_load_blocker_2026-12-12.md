# webgpu_queue_upload_spec never reaches a verdict: browser_session import load >15 min (2026-12-12)

- Spec: `test/03_system/app/browser/feature/webgpu_queue_upload_spec.spl` (tagged `@tag:in-development`).
- Symptom: running the spec spends more than 15 minutes loading the import of
  `std.gc_async_mut.web.browser_session` (line 17) and was killed before any `it`
  block executed. No PASS/FAIL verdict has ever been recorded.
- The spec is a focused split of `webgpu_js_wasm_simple_spec.spl` (see
  `browser_webgpu_js_wasm_spec_perf_2026-06-14.md`); the split did not avoid the
  load cost because the cost is in the `browser_session` import closure itself.
- Unblock condition: `browser_session` module load completes in a bounded time
  (target < 60 s) so the spec runs to a verdict; then remove the
  `@tag:in-development` header and record the result here.
