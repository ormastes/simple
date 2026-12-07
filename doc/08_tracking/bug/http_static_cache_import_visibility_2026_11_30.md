# Static cache example cannot load existing HTTP imports

- **Status:** FIXED (P2) — verified six `pub fn` exports in response/compression/zlib; `static_cache_owner_example_spec.spl` (1/1 PASS), `static_compression_cache_spec.spl` (8/8 PASS), and `static_cache_import_visibility_prevention_spec.spl` (2/2 PASS, seed interpreter)

The frozen Windows whole-test campaign reported zero passing examples and one failure for `src/lib/nogc_async_mut/http_server/static_file.spl`. The original cache example failed while importing private `build_file_response` from `std.http_server.response`, before its cache lookup could run.

The focused regression reproduces that exact boundary. It extracts the first Simple fence from the actual static-file owner, appends the original example to the complete owner source, and adds value oracles for a missing cache hit, empty entry storage, and zero current size. This preserves owner-local class semantics without copying production implementations.

The reviewed minimum repair adds `pub` to six existing implemented functions:

- `response`: `build_file_response`, `build_not_found`, `build_error`, and `build_html`, already consumed by the static-file owner and package import surface.
- `compression`: `compress_response_body`, the existing static-file dispatcher with explicit errors for unsupported or identity encodings.
- `nogc_sync_mut.compression.zlib`: `zlib_compress`, the existing in-tree pure-Simple encoder wrapper imported by that dispatcher.

All bodies remain unchanged. `types.default_response_data` already has an explicit export and was not modified. No deeper codec exports, foreign bindings, implementation replacements, development tags, or global visibility exemptions were introduced.

Baseline: exit 1, one executed case and one failure at private `build_file_response`, 76.6 seconds. After the six modifiers: exit 0, one executed case, one pass and zero failures, 67.7 seconds. The child prints `cache miss` and verifies the original empty-cache values. Producer: lazy5 build `156d68b87ed07d900f0ee4b354a390bd0269d7aa838c8`, default Simple runner, interpreter mode, no Rust runner override. Evidence: `C:/dev/simple/build/verify/windows-whole-tests-20261130/http-static-imports/baseline-owner-example.txt` and `direct-six-visible.txt` with their logs.

This verifies only the original cache example and its import boundary. It does not qualify an HTTP service, prove that every transitive codec API is visible, collect MC/DC on the selected seed, or establish compression interoperability. A separately identified zlib sync-flush completion concern remains unverified and unchanged; it requires actual produced bytes and an independent decoder before a body fix is justified.

Per-bug provider input/output and cache-read/cache-create token counts are unavailable. Comparable cohort average and ratio are unavailable; no usage numbers were estimated.
