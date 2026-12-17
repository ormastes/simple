# Browser WebGPU JS/WASM System Spec Perf Threshold - 2026-06-14

**Status:** BLOCKED (2026-12-17) - seed re-run no longer gives a pass receipt; see webgpu_js_wasm_simple_spec_timeout_regression_2026-12-17 and webgpu_queue_upload_spec_browser_session_load_blocker_2026-12-12.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status

OPEN — re-triaged 2026-09-13, see the note at the end of this file

## Summary

`test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl` passed after
the bounded `GPUDevice.createBuffer`, `GPUQueue.writeBuffer(buffer, ...)`, and
software compute encoder/submit scenarios were added, but the broad runner
remains near the perf threshold:

```text
PASSED (56485ms)
Passed: 126
Failed: 0
Duration: 56503ms
```

## Impact

The scenario coverage is valid, but the broad BrowserSession/WebAssembly/WebGPU
system spec is now slow enough to affect focused iteration. The next cleanup
should split hot queue/buffer evidence into a smaller focused unit or
integration spec while keeping the broad scenario manual intact.

## Follow-Up

- Profile which BrowserSession scenarios dominate the 126-case run.
- Keep the resolved WASM-memory queue upload scenario stable and consider
  splitting queue/buffer evidence into a smaller focused spec if broad runtime
  cost grows again.
- Keep `webgpu_js_wasm_simple_spec.spl` as broad end-to-end evidence, but avoid
  adding more expensive setup-heavy cases without splitting.

## Triage 2026-09-13 — LEFT OPEN (perf unmeasurable; the spec no longer loads here)

- **measured** (Rust seed `bin/simple` v1.0.0-rc.1, Windows): the 56 s / 126-case figure cannot be re-measured. The spec aborts in 26 s with `declared>=127 executed=0 passed=0 failed=0`, outcome=ERROR — `cannot resolve import 'plugins.backend_wasm.wasm_codegen_adapter' ... module path segment 'plugins' not found` (E1034), and the strict JIT refuses to fall back.
- **inferred**: the resolver's own help text points at `test/03_system/app/browser/feature\plugins`, a backslash-joined relative path, which suggests a Windows path-separator problem in relative import resolution rather than a genuinely missing module. Not confirmed, and not this bug.
- Verdict: OPEN. The perf/splitting follow-up is still valid work, but on this host the spec has a harder problem than being slow.


## Resolution 2026-11-13 — load blocker fixed; perf item still OPEN

- **Root cause of the load failure (measured, Linux, seed `seed-whileval`):** not a
  Windows path-separator problem. The spec imported
  `plugins.backend_wasm.wasm_codegen_adapter`, a module that has never existed at
  that path (the adapter lives at `src/compiler/70.backend/backend/wasm_codegen_adapter.spl`,
  imported elsewhere as `compiler.backend.wasm_codegen_adapter`), and built a
  `CompileOptions` struct that `backend_types.spl` no longer defines (it is
  `BackendCompileOptions`, with three more fields). Red on `origin/release/1.0.0`:
  `error: semantic: Cannot resolve module: plugins.backend_wasm.wasm_codegen_adapter`,
  `outcome=ERROR declared>=127 executed=0`.
- **Fix:** import `compiler.backend.wasm_codegen_adapter`, build wasm32 options from
  `compileoptions_default_options()`. Once the spec loaded, three Simple-script cases
  failed on `warnings.len() == 0`: the runtime always records the native-globals
  diagnostic (`browser_session_runtime.spl`, also pinned by
  `browser_script_execution_spec` and `browser_renderer_protocol_spec`). Those cases
  now require exactly that one warning, with all three Node globals `undefined`.
  The same stale import was fixed in `test/system/...` (twin) and
  `test/02_integration/compiler/wasm_e2e_spec.spl`.
- **Green:** `executed=127 passed=127 failed=0` (twin: 106/106; wasm_e2e: 4/4).
- **Perf:** 130.5 s on the seed interpreter — not comparable to the 56 s figure above,
  so the near-threshold item is not resolved; it needs a warmed-binary measurement.
