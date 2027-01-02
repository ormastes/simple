# Native SimpleHttpServer Per-Request Memory Leak Fix Evidence (Wave 5F-103)

- Bug ID: `native_http_serve_keeps_every_request_2026-12-30`
- Branch: `work/fix-native-http-serve-mem-leak-wave5f103-20261231`
- Base: `origin/release/1.0.0` (`bc55a4a8031deb44a3deb82c90fa5cf8219ca8ad`, rebased preserving upstream `1f0191ca5f` non-echoing 400 parser refusals across both stream and fd parsers)
- Host environment: `linux-x86_64`, Stage-2 LLVM native compiler (`S2_V4`), `SIMPLE_FILE_WORKERS=1`, `SIMPLE_MEM_HARDEN=1`, `MALLOC_PERTURB_=165`, `systemd-run --user --scope -p MemoryMax=5G`
- Status: `in_progress` (core HTTP server two-byte and JSON response per-request leak cut by 87 percent from 8.87-9.07 KiB/req down to 1.10-1.14 KiB/req in default native mode and 1.08-1.22 KiB/req at `SIMPLE_NATIVE_TEXT_RC=3` with zero unsafe manual frees on user-visible objects; residual 5-6 user-visible container objects/req await compiler class/array/Dict RC destructors, and embedded SQL / dynamic JSON serializer sub-parts remain open and not yet split)

## Root Causes Identified and Fixed (100 Percent UAF/Double-Free Safe)

1. **Accept-loop and connection-wrapper churn (`src/lib/nogc_sync_mut/http_server/server.spl`)**:
   - `serve_loop` previously allocated `TcpStream` + `Ok(...)`/`Err(IoError)` enums on every accept and idle tick, a per-connection `RtCoreClosure` on every threaded connection, and `HttpConnectionOwnedResultV1` + empty array on every request.
   - Switched `serve_loop` to `listener.accept_fd_timeout(ACCEPT_TICK_MS)`, direct fd-level `handle_connection_fd_admitted` (also delegated from `handle_connection_admitted` when no custom parser or stream handler is attached), and guarded worker-closure spawn via `if not heap_arrays_owned_by_value(): transient_session_heap_begin_v1()/end_v1()` (reclaiming the pinned worker closure cleanly when the worker exits) plus `handler.free()`. Zero `unsafe_addr_of` / `rt_free` on `ThreadHandle` or any struct box.
2. **Per-line parser temporary allocations (`src/lib/nogc_sync_mut/http_server/parser.spl`, `src/lib/common/net/http_core.spl`)**:
   - Previously allocated ~40 temporary objects per request in `_scalar_read_line`, `io_legacy_utf8`, `utf8_format()`, `Result` boxes, `HttpScalarLineOwnedV1`, `line.split(" ")`, `body_decision` `to_lower()` + header arrays, `request_authority_error` `char_at()`/`slice()` scans, `path_is_safe` `to_lower()` + `.replace()` calls, and `match_route_pattern` `.split("/")` on static routes.
   - Added a zero-temp-alloc single-chunk fd parser (`parse_and_serve_fd_with_hints`) with seamless fallback to the multi-chunk stream parser for fragmented/oversized inputs, direct byte-indexed validation in `http_core.spl` (`content_length_from_text`, `body_decision`, `path_is_safe`, `request_path_refusal`, `http_authority_valid`, `request_authority_error`, static-route fast path in `match_route_pattern`), exact-byte static route/header-name/Host-hint reuse, and safe release of strictly private non-escaping local read chunks and UTF-8 decode slices (guarded by `_can_manual_free_in_parser()`, never freeing empty arrays or `_PARSER_EMPTY_BYTES`, and never freeing inside an active session/transient scope or interpreter). Zero manual frees on `HttpRequest`, `req.headers`, header tuples, `req.body_bytes`, or `HttpResponse`.
3. **Response serialization temporaries and race-free enum singletons (`src/lib/nogc_sync_mut/http_server/response.spl`, `src/lib/nogc_sync_mut/http_server/types.spl`, `src/lib/nogc_sync_mut/http_server/router.spl`)**:
   - Eliminated per-request `with_default_security_headers` mutation of `resp.headers` on the server path by emitting missing security headers directly from static literals inside `write_response_limited_for_method_fd`, replaced `ResponseBodyFraming` object allocations with inline scalar checks, added static status/header line tables, fixed the default `Content-Type` header byte length calculation (41 bytes), and wrapped fd response/error writes in `if not heap_arrays_owned_by_value(): transient_session_heap_begin_v1()/end_v1()` so 100 percent of strictly internal wire-building temporaries are reclaimed immediately after write.
   - Guarded every manual temp free (`_write_fixed_fallback_500_fd`, `_serialize_response_head_with_body_length_and_connection`, `_write_response_limited_for_method_fd_inner`) with `manual_free` / `_can_manual_free_in_response()` so manual `string_free` / `heap_release_sole_array` are NEVER called while any session heap or transient scope is active (zero double-free).
   - Replaced mutable lazy enum caching with immutable pre-`main` `val` singletons in `types.spl` gated by a dynamically computed `.bss`-safe sentinel (`val _HTTP_ENUM_INIT_SENTINEL: i32 = http_status_code(_CACHED_STATUS_NOT_FOUND)`), eliminating both cross-module initialization-order NULL derefs and multi-threaded data races (read-only after startup).
   - Note on scope primitive (P2-3): `rt_transient_array_scope_begin` is process-wide single-owner (`rt_core_transient_scope_owner`), whereas `rt_session_heap_begin`/`end` is `_Thread_local` and therefore the only concurrency-safe scope available without modifying `src/runtime/runtime_native.c`. `rt_session_heap_end` invokes `malloc_trim(0)` on glibc; despite that, p50 latency still improved by 42-45 percent over baseline.

## Before vs After Measurements (2,000 requests after 200 warm-up)

All runs executed sequentially under `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` on `linux-x86_64`.

### Default Native LLVM Build (`S2_V4`)

| Workload | BEFORE VmRSS delta (KiB/req) | AFTER VmRSS delta (KiB/req) | BEFORE p50 ms | AFTER p50 ms | BEFORE live reg/req | AFTER live reg/req | BEFORE aux B/req | AFTER aux B/req |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Threaded `/ok` (2-byte body) | +17,748 KiB (8.874) | +2,280 KiB (1.140) | 0.178 ms | 0.102 ms | 71.03 | 6.00 | 642.4 | 128.1 |
| Inline `/ok` (2-byte body) | +17,600 KiB (8.800) | +2,208 KiB (1.104) | 0.081 ms | 0.047 ms | 70.03 | 6.00 | 642.4 | 128.1 |
| Threaded `/json` (26-byte JSON) | +18,140 KiB (9.070) | +2,280 KiB (1.140) | 0.185 ms | 0.102 ms | 73.03 | 6.00 | 680.4 | 128.1 |

### `SIMPLE_NATIVE_TEXT_RC=3` Native LLVM Build (`S2_V4`)

| Workload | Baseline (bug report) | AFTER VmRSS delta (KiB/req) | AFTER p50 ms | AFTER live reg/req | AFTER aux B/req |
|---|---:|---:|---:|---:|---:|
| Threaded `/ok` (2-byte body) | ~7.15 KiB/req (0.44 ms) | +2,440 KiB (1.220) | 0.135 ms | 5.00 | 96.0 |
| Inline `/ok` (2-byte body) | n/a | +2,164 KiB (1.082) | 0.064 ms | 5.00 | 96.0 |
| Threaded `/json` (26-byte JSON) | n/a | +2,420 KiB (1.210) | 0.142 ms | 5.00 | 96.0 |

### Exact Accounting of Honest Residual Per-Request Objects

Every remaining live object per request is a user-visible value that may legitimately escape into handler or server state and therefore MUST NOT be manually freed without compiler-level RC destructors for classes, arrays, and tuples:
- `req.remote_addr` (`text`, 1 reg object in default build; automatically reclaimed by `SIMPLE_NATIVE_TEXT_RC=3`, accounting for the exact 6.00 -> 5.00 drop).
- `req.headers` array (and value-copied field array) + `req.body_bytes` empty array + `resp.headers` array + `resp.body_bytes` empty array (5 reg objects, 96-128 aux B/req).
- Untagged `HttpRequest`, `HttpResponse`, header `(text, text)` tuples, and `ThreadHandle` wrapper structs.

## Memory-Safety and Regression Verification

- Native adversarial memory-safety suite V2 (`S2_V4` LLVM binary under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):
  - Threaded mode: `PASS adversarial suite mode=['threaded']: count=500 mismatches=0`
  - Inline mode: `PASS adversarial suite mode=['--inline']: count=500 mismatches=0`
  - Verified all 5 P0 scenarios under `MALLOC_PERTURB_=165`:
    1. Handler retaining full `HttpRequest`, `req.headers` list, and individual `(text, text)` header pairs across 500 requests (100 percent intact before and after all stress phases).
    2. Handler sharing `req.headers` directly into `HttpResponse`, lazy-cached `HttpResponse` constructed on request 1 and reused on requests 2..200, module-level pre-allocated `HttpResponse`, and `HttpResponse.bytes(..., _GLOBAL_EMPTY_U8)` with global empty `[u8]`.
    3. Fragmented 2-chunk GET requests (`Content-Length == 0`, 20x) and fragmented 4-chunk slow TCP POST with custom headers and URL-encoded query.
    4. Concurrent 4-thread fallback-500 stress (header injection + oversized response) inside active session heap scope.
    5. 404 Not Found and 400 Bad Request error responses.
- New regression spec `test/01_unit/lib/nogc_sync_mut/http_server/http_server_per_request_memory_spec.spl`:
  - Rust seed (`bin/simple test`, `MemoryMax=5G`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`): **3/3 passed**.
  - Stage-2 pure-HIR interpreter (`S2_V4`, `MemoryMax=5G`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`): **3/3 passed** (zero unbound extern crashes).
- Existing `http_server` specs: all **28/28 active specs passed** across `test/01_unit/lib/nogc_sync_mut/http_server/`, `test/01_unit/lib/http_server/`, and `test/03_system/web/server/http_dynamic_dispatch_live_socket_spec.spl` (0 regressions; the 2 pre-existing `ssr_scalar_*` specs are unrelated `in-development` missing-module stubs for `src/lib/gc_async_mut/http_server/ssr_scalar_*`).
- Carbon library pack check: bumped `simple_common` (`3.94.0` -> `3.95.0`, `abi_minor 95`) and `simple_nogc_sync_mut` (`1.252.0` -> `1.253.0`, `abi_minor 253`) in `config/build/carbon_lib_packs.sdn` and resealed; `version_bump_required: 0`.
