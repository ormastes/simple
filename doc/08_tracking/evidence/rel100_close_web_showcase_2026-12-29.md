# Web Showcase End-to-End Closure Evidence (`web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01`, 2026-12-30)

- **Verdict:** **PASS — CLOSED** (`BUILD_EXIT=0`, `RUN_EXIT=0`, `style_end` `291 ms` across `3498/3498` nodes, `budget-break` count `0`, `render-degraded` count `0`, `web_standards_showcase status=measured`)
- **Environment:** `linux_aarch64` (`spark-f0ce`)
- **Source SHA:** `e781d4b9d58a9f383d447a370824f8bb21dbaa12`
- **Stage-2 Binary:** `/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256=78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`, LLVM backend)
- **Built Executable:** `/tmp/rel100-web-showcase-e2e/web_render_file_gui_v5` (`sha256=2dc3ff82c048e261a6130d56dadeecd9ec49bde4622c13701471a577c81777b8`)
- **Build Window:** `2026-12-29T19:45:34Z` .. `2026-12-29T23:55:10Z` (`4h09m36s`, `16` shards `m0..m15`, `sealed_failed=0`, `borrow_failed=false`)

## Commands Run

```sh
SIMPLE_LIB=src SIMPLE_BINARY="$STAGE2" "$STAGE2" native-build \
  --entry examples/06_io/ui/web_render_file_gui.spl \
  --backend llvm --threads 4 \
  --cache-dir /tmp/rel100-web-showcase-e2e/cache \
  -o /tmp/rel100-web-showcase-e2e/web_render_file_gui_v5

SIMPLE_WEB_PHASE_TRACE=1 SIMPLE_2D_BACKEND=cpu timeout 180 \
  /tmp/rel100-web-showcase-e2e/web_render_file_gui_v5
```

## Acceptance Verification

| Check | Measured | Requirement | Verdict |
|---|---|---|---|
| `BUILD_EXIT` | `0` | `0` | **PASS** |
| `RUN_EXIT` | `0` | `0` | **PASS** |
| `[web-phase] phase=style_end` | `elapsed_ms=291` (3498/3498 nodes; second pass `elapsed_ms=0`) | present | **PASS** |
| `budget-break` lines | `0` | `0` | **PASS** |
| `render-degraded` lines | `0` | `0` | **PASS** |
| `web_standards_showcase` | `status=measured width=3840 height=2160 dpi=300 pixels=8294400 checksum=821041839 nonzero=true requested=cpu resolved=cpu source=cpu_mirror render_us=4718621` | `status=measured` | **PASS** |
| Style/Font Memo | `style_memo hits=1855 misses=127 font_hits=2285 font_misses=639` | — | — |
| Layout / Compose / Paint | `layout=314ms compose_shaping=540ms paint=3896ms` | — | — |

## Verbatim Key Output Lines

```text
BUILD_EXIT=0
RUN_EXIT=0
[web-phase] phase=style_end elapsed_ms=291
[web-phase] style_memo hits=1855 misses=127 font_hits=2285 font_misses=639
[web-phase] phase=layout elapsed_ms=314
[web-phase] phase=compose_shaping elapsed_ms=540
[web-phase] phase=document elapsed_ms=540 cache_hit=false
[web-phase] phase=paint elapsed_ms=3896 repeated=false
[web-phase] phase=style_end elapsed_ms=0
web_standards_showcase status=measured path=examples/06_io/ui/browser_common_elements_showcase.html html_bytes=138108 inventory_version=web-renderable-feature-inventory-v1 inventory_html_count=113 inventory_css_count=284 width=3840 height=2160 dpi=300 pixels=8294400 checksum=821041839 nonzero=true requested=cpu resolved=cpu source=cpu_mirror backend_handle=0 device_identity=0 render_us=4718621 first_present_submitted_us=0 first_complete_frame_us=0 first_complete_frame_under_1s=false scanout_status=unverified comparison_admitted=false
```

## Contributing Fixes on `release/1.0.0`

- PR `#22001`: core-C implementations of all 7 `rt_browser_http_job_*` symbols (`src/runtime/runtime_core_host_services.c`, `runtime.h`).
- PR `#22202`: JS engine `s.slice(i, i + 1)` payload fixes (`interpreter_eval.spl`, `coroutine.spl`), pure-Simple `test/helpers/*` closure & bare `with EXPR:`.
- PR `#22245`: `SymbolId.invalid()` -> `SymbolId(id: -1)` in `expression_core.spl:897,899`.
- PR `#22296`: `ProfileKey(...)` invalid-slot fallback fix in `hotspot_service.spl:452,465`.
- PR `#22317`: `val ch: text = v.slice(ei, ei + 1)` in `interpreter_async.spl:735`.
- Prior intentional `REQ-WEB4K-006`/`REQ-WEB4K-007` drop of DOM marker injection is already documented and tested by `web_showcase_vector_font_evidence_style_budget_spec.spl` (`2/2 PASS`).
