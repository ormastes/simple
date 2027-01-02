# Wave N Spec `to_be_close_to`, Sync H3 `:status`, and Shared JIR Parity Closures (2027-01-02)

- **Lane:** `rel100-wN-spec-h3-jir-closures`
- **Host / Environment:** `linux_x86_64`
- **Admitted Stage-2 LLVM binary (`S2_WM2`):**
  - `source_sha=f93d6ac92b2434a926ab648890eca4039f73b76e`
  - `candidate_sha256=e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`
  - `admission_identity=540d7ab885e13091d8323502b3de17858ed1917cef90c866c8f03c7e9fdaa90f`
- **Rust seed (unit interpreter):** `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`
- **Carbon Pack Review:** `simple_nogc_sync_mut` patch bump `1.254.0 -> 1.254.1` (zero public ABI/trait expansion; verified via `build-carbon-libs.shs --check-versions`).

## 1. `[P2]` `spec_to_be_close_to_always_fails_2027_01_02` — `open -> closed` (`allowed_common_global`, `testing.spipe`)

- **Root Cause:** `ExpectHelper.to_be_close_to(expected: f64, tolerance: f64)` in `src/lib/nogc_sync_mut/spec.spl` computed `val diff = self.value - expected` directly on erased `self.value: any` and compared `diff < 0` against integer `0` (whereas sibling matchers `to_be_greater_than` / `to_be_less_than` normalize via `_expect_num_kind` and `.to_float()`).
- **Fix:** Normalized `self.value` and `expected` through `_expect_num_kind` and `.to_float()` in `ExpectHelper.to_be_close_to`, explicitly handling integers, floats, scientific notation, negative differences, `+/-inf`, `NaN`, negative tolerance, and non-numeric inputs while reporting `diff: {diff_text}` in failure diagnostics; added the `_expect_helper_slots.len() == 0` guard in `ExpectScalarMatcher::to_be_close_to`.
- **Verification (live admitted Stage-2 `S2_WM2 run`):**
  - `test/01_unit/lib/nogc_sync_mut/spec_to_be_close_to_repro_spec.spl`: **1/1 PASS (`outcome=OK`, `RC=0`)** (`expect(0.5).to_be_close_to(0.5, 0.000001)` + tolerance bounds + `.not_()`).
  - `test/01_unit/lib/nogc_sync_mut/spec_to_be_close_to_prevention_spec.spl`: **2/2 PASS (`outcome=OK`, `RC=0`)** (integers, zero tolerance, negative diffs, NaN, negative tolerance).

## 2. `[P3]` `sync_h3_response_drops_status_2027-01-02` — `open -> closed` (`allowed_common_global`, `core_lib.http`)

- **Root Cause:** `h3_frame_encode_headers` in `src/lib/nogc_sync_mut/http_server/h3_server.spl:97` passed `pair.0` (`":status"`) directly to `header_field_injects`, which rejects `:` as a non-token character, silently dropping `:status` so `h3_encode_response(200, [], [])` and `h3_encode_response(404, [], [])` emitted identical bytes.
- **Fix:** Stripped a single leading `:` before `header_field_injects` and enforced lowercase token names (`token == token.to_lower() and not header_field_injects(token, pair.1)`), mirroring `src/lib/nogc_async_mut/io/quic/h3_stream.spl:548`. Strengthened `test/01_unit/lib/nogc_sync_mut/http_server/server_harden_perf_spec.spl` to assert `r_clean != r_404`.
- **Verification:**
  - `test/01_unit/lib/nogc_sync_mut/http_server/sync_h3_response_status_repro_spec.spl`: **1/1 PASS**.
  - `test/01_unit/lib/nogc_sync_mut/http_server/sync_h3_response_status_prevention_spec.spl`: **1/1 PASS** (200/204/404/500 distinct + rejects `:`, `::status`, `:Status`, CRLF, uppercase).
  - `test/01_unit/lib/nogc_sync_mut/http_server/server_harden_perf_spec.spl`: **17/17 PASS**.
  - Live `S2_WM2` native LLVM build & execution (`103` modules / `95` objects, bin sha256 `adf7acdd2aad3e9f200d772e8d8c4e004c7408a8fc00f58518ccd2994992f7b2`): `S2_H3_STATUS ok=true h200_len=5 h404_len=5 r200_len=8 r404_len=8` (`RC=0`).

## 3. `[P3]` `shared_jir_parity_invalidation_case_counts_inlined_call_2027-01-02` — `open -> closed` (`allowed_common_global`, `app_lib.browser_engine`)

- **Root Cause:** In `test/01_unit/lib/gc_async_mut/gpu/browser_engine/script/simple_script_shared_jir_parity_spec.spl`, the invalidation test defined `fn h(x): return x + 1`, which JIR inlined directly into `run_h()`, keeping `native_entry_count(old_h_idx * 2)` at `0` even though `run_h` compiled natively.
- **Fix:** Gave both definitions of `h(x)` a bounded loop preserving exact outputs (`"10"`, `"280"`) so JIR compiles and enters `h`'s own slot before and after redefinition. Added distinct prevention spec `test/01_unit/lib/gc_async_mut/gpu/browser_engine/script/simple_script_shared_jir_invalidation_prevention_spec.spl` exercising three consecutive redefinitions.
- **Verification:**
  - Pre-fix: `simple_script_shared_jir_parity_spec.spl` **7/8 PASS, 1 FAIL**.
  - Post-fix: `simple_script_shared_jir_parity_spec.spl` **8/8 PASS**, `simple_script_shared_jir_invalidation_prevention_spec.spl` **1/1 PASS**.
