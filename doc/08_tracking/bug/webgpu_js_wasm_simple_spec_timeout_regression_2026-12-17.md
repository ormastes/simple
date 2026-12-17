# webgpu_js_wasm_simple_spec runtime regression: 130 s to 900 s timeout - 2026-12-17

**Status:** OPEN (P2) - found while closing out the C1 perf row.

`test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl` passed
`executed=127 passed=127` in 130.5 s on the seed interpreter on 2026-11-13
(see `browser_webgpu_js_wasm_spec_perf_2026-06-14.md`). At tip `2422b1d5c6e`
(2026-12-16, seed `simple-local-20261205-lazyjit-beta.exe`, sha256 prefix
`6a41f4bbd2b67f60`, `--mode=interpreter`, windows_x86_64) it no longer finishes:

- `C:/dev/keep/plan2-logs/c5-census-webgpu/webgpu_before.log`:
  `executed=0 ... reason=child-died-early exit_code=143 elapsed_ms=896389 budget_ms=930000`
- `C:/dev/keep/plan2-logs/c5-census-webgpu/webgpu_after.log`:
  `executed=1 timeout=1 reason=child-timeout budget_ms=900000`

That is 7x or worse than the 130.5 s baseline and is not an allowable regression.
Cause is not bisected. Next steps: bisect release/1.0.0 since 2026-11-13, profile
the spec, fix the lane (not only record it). Related:
`webgpu_queue_upload_spec_browser_session_load_blocker_2026-12-12.md`.
