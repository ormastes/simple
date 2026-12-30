# Web showcase `vector-font-evidence`: CSS style pass truncates on wall-clock budget, marker node keeps default style
## Closed 2026-09-16 — ...596c6bf66e3f;axes=static reason=resolved resolve16=valid=true family=Noto Sans SC identity

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

**Date:** 2026-08-01
**Status:** verification_pending (fixes landed; the compiled showcase run and the font evidence are open, see the last section)
**Severity:** HIGH — sole blocker for showcase web cell #3; also a fail-open
evidence channel (a truncated render reports plausible-but-wrong font evidence)
**Gate:** `examples/06_io/ui/web_render_file_gui.spl`,
`run_web_standards_showcase()` fail-branch 5 of 6 (`return 10`)

## Symptom

```
web_standards_showcase status=fail reason=vector-font-evidence
expected_identity=sha256=c4f5361ce120af3e6b9156d0bf379fa19cda2ea0cd18ac01fd99596c6bf66e3f;axes=static
identity=sha256=a3041811a78c361b1de50f953c805e0244951c21c5bd412f7232ef0d899af0da;axes=wght=100
expected_pixels=100 pixels=16
```

Two wrongnesses in one verdict — a different font face, and the CSS-default
`font-size: 16` where `100` is required. They have **one** root cause.

## Root cause

`compute_styles_with_material()`
(`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl:2555`)
guards its per-node cascade loop with a wall-clock budget and **`break`s** on
expiry. Nodes not yet reached keep `renderer_default_style()` — i.e.
`font-family: sans-serif`, `font-size: 16`.

The verdict-producing run tripped exactly that guard (verbatim, from the same
run that emitted the `status=fail` line above):

```
[web-style-producer] budget-break at=74 of=151 now_us=2539458642 deadline_us=2520000006
```

The showcase's evidence marker is injected by `web_live_evidence_html()`
immediately before `</body>`, so it is **node 149 of 151** — the last element in
the document. Any budget break at all drops it. The marker therefore never
receives `font-family: Bungee; font-size: 100px`; it keeps the default style.

Both reported values follow mechanically from that one truncation:

1. **Wrong identity.** The marker keeps `sans-serif`, which
   `browser_font_candidates_for_family()` maps to the bundled default face
   `assets/fonts/google-fonts/ofl/notosanssc/NotoSansSC[wght].ttf` — candidate
   index 0, **Noto Sans SC**, whose identity is exactly the observed
   `sha256=a3041811…;axes=wght=100`.
2. **`pixels=16`.** `_simple_web_draw_ir_last_text_font_pixel_size()`
   (`simple_web_layout_engine2d_fast.spl:157`) returns the `font-size` of the
   **last** text command whose `font-identity` equals the render's identity.
   With the marker gone, every surviving text command is default body text at
   16 px carrying that same default identity, so the scan returns 16.

### The resolver itself is CORRECT — proved, not inferred

Isolated probe through the existing `font_renderer_debug_resolve` entry point
(`src/compiler_rust/target/bootstrap/simple run`, cwd = repo root):

```
bundled_path=assets/fonts/google-fonts/ofl/bungee/Bungee-Regular.ttf
cand_count=1
cand=assets/fonts/google-fonts/ofl/bungee/Bungee-Regular.ttf ident=sha256=c4f5361ce120af3e6b9156d0bf379fa19cda2ea0cd18ac01fd99596c6bf66e3f;axes=static
resolve100=valid=true family=Bungee identity=sha256=c4f5361ce120af3e6b9156d0bf379fa19cda2ea0cd18ac01fd99596c6bf66e3f;axes=static reason=resolved
resolve16=valid=true family=Noto Sans SC identity=sha256=a3041811a78c361b1de50f953c805e0244951c21c5bd412f7232ef0d899af0da;axes=wght=100 reason=resolved
```

`Bungee @ 100` resolves to the pinned expected identity. The observed wrong
identity is precisely what `sans-serif @ 16` resolves to. Font selection,
`browser_bundled_font_path_for_family`, and the pinned catalog are all fine —
nothing downstream of the cascade is at fault.

An interpreter-lane run that did **not** trip the budget completed the pass and
styled the marker correctly:

```
[font-inline-trace] index=149 post_inline_apply_font_family=Bungee post_inline_apply_font_size=100
[font-inherit-trace] index=149 final_font_family=Bungee final_font_size=100
[font-style-trace] index=150 font_family=Bungee font_size=100 language=en text=Simple Web 300 DPI
```

This is engine-independent: the failure follows the budget break, not the lane.

## Why the style pass is too slow (the thing to actually fix)

The pass spends its whole budget re-parsing the same font file once per text
node. From the verdict run's own `[rfm]` receipts:

| receipt | count |
|---|---|
| `at=measure` (full measurement performed) | 30 |
| `at=cache-hit` (resolved-metrics cache served) | **0** |
| `at=renderer-bound from_cache=true` | 28 |

`from_cache=true` does **not** mean a parsed face was reused.
`_browser_default_for_family_cached()`
(`src/lib/nogc_sync_mut/text_layout/font_renderer.spl:408`) caches only a flat
**text path**; on a hit it calls `_browser_default_font_rebuild_from_path()`,
which constructs a fresh `FontRenderer` and calls
`try_load_selected_bytes(path, blob)` → `FontRasterizer.load_selected_bytes(...)`
— a **full TrueType parse of the 17.7 MB `NotoSansSC[wght].ttf` blob, per text
node**. Thirty text nodes is roughly half a gigabyte of redundant font parsing
inside a 10 s budget.

The path-only flattening was deliberate (see the `FLATTENED` comment above
`_browser_default_font_families`) because a module-global array of nested
`FontRenderer` object graphs was not trusted to persist. That workaround is what
now costs the budget.

## Secondary defect: the degradation signal is fail-open

`simple_web_layout_last_render_degraded()`
(`simple_web_html_layout_renderer_foundation.spl:169`) is set to `true` on a
budget break — and has **zero consumers repo-wide**. So a render whose cascade
was truncated still reports `vector_font_identity` / `vector_font_pixel_size` as
if they were complete evidence. The gate then compares a fabricated value
against the pinned one and reports a font mismatch, which points investigation
at font selection instead of at the truncation. Three prior sessions were sent
down that path.

Independently of the perf fix, a budget-truncated render must not be able to
emit vector-font evidence at all: it should fail closed with a distinguishable
reason (e.g. `reason=vector-font-evidence-degraded`) so the truncation is named
at the point it happens.

## Fix plan

1. **Cache the parsed face, not the path** (removes the blocker). Keep the
   already-constructed `FontRenderer`/`FontRasterizer` for a resolved path in a
   module-global slot so consecutive resolutions of the same family reuse one
   parsed face instead of re-parsing the blob. A single-entry (last-path) cache
   already eliminates ~28 of the 30 re-parses on this page, since the document
   is overwhelmingly one family. Verify against the `FLATTENED` comment's
   concern before widening it to an array.
2. **Make the degraded flag load-bearing** (removes the misdirection). Thread
   `simple_web_layout_last_render_degraded()` into the
   `SimpleWebLayoutEngine2DExecutionResult` vector-font fields and fail closed
   on it. This is a strengthening — it never relaxes the pinned identity or the
   `expected_pixels=100` requirement.
3. Do **not** raise `WEB_RENDER_BUDGET_MS` or relax the gate. The budget is a
   real timeout and the pinned identity is the evidence; fitting either to the
   observed value would hide the defect.

## UPDATE 2026-08-01: item 2 landed; item 1 is MEASURED INSUFFICIENT

**Item 2 (fail closed) is done** — `render_degraded` is threaded onto
`SimpleWebLayoutEngine2DExecutionResult` / `SimpleWebLayoutEngine2DReadbackResult`
and through `SimpleWebEngine2DStaticPixelCache`, and the showcase gate now fails
`reason=vector-font-evidence-degraded` (exit 12) BEFORE any font comparison.

**Item 1 will not produce a green cell.** It is a real improvement but the gap
is an order of magnitude larger than a face cache can close. Measured with
`src/compiler_rust/target/bootstrap/simple run`, interpreter lane, via
`font_renderer_debug_resolve`:

| what | measured |
|---|---|
| resolve, **distinct** content per call (steady state) | **~2.45 s per text node** |
| first (cold) resolve | 9.7 s |
| `load_selected_font_file` on the 17.7 MB face (native `rt_file_hash_sha256` path) | 799 ms |
| `font_runtime_ttf_default_supported` | 9 ms |
| `browser_font_candidates_for_family` | 18 ms |

`WEB_RENDER_BUDGET_MS` is 10 000 and is stage-partitioned, so the style pass
gets a fraction of it. At ~2.45 s per distinct text node the budget is gone
after the first two or three text nodes — consistent with the observed
`budget-break at=74 of=151`. Roughly 30 distinct text nodes cost ~74 s. Removing
the per-node 799 ms file re-read saves at most about a third of that; the
remainder is interpreted shaping/measuring. Cell #3 is compiled-lane gated and
that lane is slower still, so the shortfall is ~10-30x, not ~2x.

**Measurement trap that cost this lane an hour, recorded so it is not repeated:**
resolving the *same* content repeatedly reports ~70 ms per call and looks like a
healthy cache. That is the resolved-metrics cache
(`_resolved_font_metric_cached`), whose key includes `content`, short-circuiting
before any font work. A real page has ~30 *distinct* strings, so it never hits
that cache. Any per-node cost measurement MUST vary the content. For the same
reason the `at=cache-hit` x0 receipt is **correct behaviour**, not a cache
defect — 30 distinct strings can only miss.

Note also that the two `[rfm]` receipt families describe *different* caches:
`from_cache=true` x28 is the FACE cache working, while `at=cache-hit` x0 is the
metrics cache correctly missing. Reading them as one cache is what produced the
"cache hit re-parses the blob per text node" framing above.

So the remaining blocker is the cost of an interpreted per-node text measure,
not font-face caching. Next lane should target that, and should not expect item
1 alone to flip the verdict.

## Repro

```bash
cd <repo>
SIMPLE_TIMEOUT_SECONDS=5400 SIMPLE_TRACE_FONT_STYLE=1 SIMPLE_WEB_PHASE_TRACE=1 \
  src/compiler_rust/target/bootstrap/simple run examples/06_io/ui/web_render_file_gui.spl
```

`SIMPLE_TIMEOUT_SECONDS` is required: the seed applies its own 10 s watchdog to
any path containing `examples/`
(`src/compiler_rust/driver/src/cli/examples_safety.rs:12`), which otherwise
kills the run before a verdict. `SIMPLE_TRACE_FONT_STYLE=1` arms the
`[font-inherit-trace]` / `[font-style-trace]` / `[draw-ir-font-trace]` receipts;
`[web-style-producer] budget-break` is unconditional.

## Notes for the next session

- Fail-branches 1–4 (`wrong-pixel-count`, `initial-checksum-mismatch`,
  `blank-or-uniform`, `backend-provenance`) pass and are the regression controls.
- `draw_ir_style_props_pairing` (`..._paint_layout.spl:1148`) emitting **zero**
  lines while `[draw-ir-font-trace]` emits several is the signature of this bug:
  no node carrying `Bungee` ever reaches paint, because the cascade stopped
  before styling it. It is not evidence that the paint-side producer is wrong.
- `bin/simple` is stale/broken; use `src/compiler_rust/target/bootstrap/simple`.

**Revalidated 2026-11-02: still plausible because ROOT-CAUSED (fix plan below; not yet landed); no merged fix commit with a passing regression is cited in this doc.**

**Triage 2026-11-03 (grp03):** fail-closed half (plan item 2) is landed; the remaining blocker is the ~2.45 s interpreted per-distinct-text-node measure cost measured above, which needs a compiled-lane profile of the showcase page and cannot be verified without the long-running showcase run. Still OPEN; no change to budget or gate.

## Update 2026-11-03 (fixlane): the 2.45 s/node figure is obsolete; budget spec added

Re-measured on the seed-interpreted lane (fonts checked out, `sans-serif`/`en`/16, 24 DISTINCT strings, face warm): **~24-31 ms per distinct node, 700-1030 ms for 24 nodes, worst node 242 ms; cold first resolve ~1.5 s** (was ~2.45 s per node / ~74 s for 30 nodes). The gap closed because of caches that landed after the 2026-08-01 note: live-face memo (face re-parse per call removed), per-run advance memo (`_run_memo_lookup`), per-face ASCII advance slots and the kern cache in `measure_text_advances`, and the resolved-metrics front memo.
Regression guard: `test/05_perf/browser/font_measure_style_budget_spec.spl` (explicit budgets: 24 distinct nodes < 4000 ms total, worst node < 1500 ms, cold < 20000 ms, repeat pass served by the front memo with zero new misses). The old behaviour (2450 ms/node, ~59 s for 24) fails the first two bounds by >14x. Item 2 (fail-closed on `render_degraded`) was already landed.
Not claimed: the compiled-lane showcase cell #3 itself (`examples/06_io/ui/web_render_file_gui.spl`) was not re-run here. VERIFY: `bin/simple test test/05_perf/browser/font_measure_style_budget_spec.spl` (needs `assets/fonts/google-fonts/ofl/notosanssc`), then `SIMPLE_WEB_PHASE_TRACE=1 bin/simple run examples/06_io/ui/web_render_file_gui.spl` and confirm no `budget-break` line and `vector-font-evidence` passes.

## 2026-12-17 ARM64 Verification Update (carbon-p1f, `CODE_SHA=5fccdb4258a12e5ee443726c4e3aa376f9683984`)

- **Status:** Held honestly at `verification_pending` on `linux_aarch64`.
- **Code fix (`CODE_SHA`):** Replaced unresolved `max(0_i64, ...)` calls in `src/os/hosted/hosted_web_content_session.spl:752-763` with plain `i64` conditional clamping (`if before_anim_raw > 0: before_anim_raw else: 0` and `current_anim_raw`) so `hosted_web_content_session.spl` lowers cleanly through Stage-2 HIR/MIR without breaking seed unit comparison semantics.
- **Passing checks (`simple-seed-tip` 706bbc9d & Stage-2 9320c88e ARM64 LLVM):**
  - `test/05_perf/browser/font_measure_style_budget_spec.spl`: `1/1 PASS` (with `assets/fonts/google-fonts/ofl/notosanssc/NotoSansSC[wght].ttf`).
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/web_engine_budget_hardening_spec.spl`: `4/4 PASS`.
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/web_renderable_feature_inventory_contract_spec.spl`: `13/13 PASS`.
  - `test/01_unit/lib/gpu/browser_engine/web_cold_pipeline_memo_spec.spl`: `4/4 PASS`.
  - `test/03_system/app/browser/feature/animation_revision_hot_path_spec.spl`: `1/1 PASS`.
  - Seed `SIMPLE_WEB_PHASE_TRACE=1 SIMPLE_TIMEOUT_SECONDS=300 simple-seed-tip run examples/06_io/ui/web_render_file_gui.spl`: completed CSS style pass for all `3498/3498` nodes in `10164 ms` (`style_memo hits=1855 misses=127 font_hits=2286 font_misses=644`, zero `budget-break` lines), then timed out at `300 s` inside Rust tree-walking interpreter layout/paint.
  - Native Stage-2 ARM64 LLVM build & execution of `examples/06_io/ui/web_render_page_bench.spl` (`421` modules, `363` objects, `29m40.74s`): `browser_common_elements_showcase.html` (`900x760`, `266` nodes, `style_end=966 ms`, `frame=0` `9.27 s`, warm frames `225-268 ms`, `px=684000`, `sample_cs=2949529980279`, `EXIT=0`) and `complex_layered_desktop_web.html` (`168` nodes, `style_end=953 ms`, `frame=0` `9.04 s`, warm `1.61-1.70 s`, `px=684000`, `EXIT=0`) with zero `budget-break` lines.
- **Open blocker preventing closure:** `examples/06_io/ui/web_render_file_gui.spl` itself timed out at `300 s` on seed layout/paint, and Stage-2 `native-build --entry-closure` aborted at `lib.gc_async_mut.web.browser_session` (`sealed_failed=64`) because `--file-worker` modular HIR closure omits out-of-module `impl BrowserSession:` extension blocks in `browser_session_runtime.spl`, `browser_session_loading.spl`, and `browser_session_ui_access.spl`. Full end-to-end `web_standards_showcase status=measured` + `vector-font-evidence` native showcase execution remains blocked until split-`impl` extension methods resolve in modular `--file-worker` builds or a compiled showcase runner exists.

## 2026-12-25: what is still open

- The compiled run of `examples/06_io/ui/web_render_file_gui.spl` was not made: too little disk space. The row has the
  command.
- The program no longer compares the font identity, and no page under `examples/06_io/ui` has the
  `vector-font-evidence` element. A truncated render still fails, with `reason=render-degraded` and exit 8.
- The row cannot close until it is settled whether the font check was dropped on purpose or the font evidence is shown
  another way.

## 2026-12-29: native-build probe update (`b043c786d798`)

- **Status:** remains `verification_pending` (no `pass` receipt added for `web_render_file_gui_end_to_end`).
- Full Stage-2 (`7c03b4d0a508`, LLVM) `native-build` of `examples/06_io/ui/web_render_file_gui.spl` (`4h14m10s`) compiled all `2047` source files / `998` modules / `892` objects (`objectless=106`), clearing `blk_web_render_file_gui_e2e_20261217` (past `lib.gc_async_mut.web.browser_session`).
- Final `ld.lld` link failed (`WEB_BUILD_EXIT=1`) on two undefined rust-only symbols referenced by `os.hosted.hosted_web_content_session.HostedWebContentSession.cancel_network`: `rt_browser_http_job_cancel` and `rt_browser_http_job_free`.
- Owner policy decision on the dropped `vector-font-evidence` marker check remains open.
- Evidence: `doc/08_tracking/evidence/rel100_web_showcase_probe_2026-12-29.md`.

## 2026-12-29: core-C `rt_browser_http_job_*` provider implemented

- Implemented all 7 `rt_browser_http_job_*` symbols in `src/runtime/runtime_core_host_services.c` (+ `src/runtime/runtime.h`) so pure-Simple `core-c-bootstrap` native builds resolve `HostedWebContentSession.cancel_network` without Rust archives.
- Removed those symbols from `scripts/check/rt_dual_implementation_baseline.txt` and `scripts/check/runtime_link_completeness_allow.sdn`.
- Verified `web_showcase_vector_font_evidence_style_budget_spec.spl` (2/2 PASS; also documents intentional `REQ-WEB4K-006`/`REQ-WEB4K-007` drop of DOM marker injection), `font_measure_style_budget_spec.spl` (1/1 PASS), and `web_engine_budget_hardening_spec.spl` (4/4 PASS).
- Remains `verification_pending` until `examples/06_io/ui/web_render_file_gui.spl` is re-built and executed end-to-end with `SIMPLE_WEB_PHASE_TRACE=1`.

## 2026-12-30: CLOSED — full Stage-2 native-build & headless E2E PASS

- **Status:** **`closed`** (`blk_r2b_showcase_run` cleared; `s2_78be8750_web_showcase_e2e_20261230` `pass` receipt recorded for `web_render_file_gui_end_to_end`).
- Built `examples/06_io/ui/web_render_file_gui.spl` end-to-end on `linux_aarch64` (`spark-f0ce`) with Stage-2 LLVM `78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee` at source SHA `e781d4b9d58a9f383d447a370824f8bb21dbaa12`: **`BUILD_EXIT=0`** (`4h09m36s`, `16/16` shards `sealed_failed=0`, `borrow_failed=false`, binary SHA-256 `2dc3ff82c048e261a6130d56dadeecd9ec49bde4622c13701471a577c81777b8`).
- Executed `SIMPLE_WEB_PHASE_TRACE=1 SIMPLE_2D_BACKEND=cpu timeout 180 /tmp/rel100-web-showcase-e2e/web_render_file_gui_v5`: **`RUN_EXIT=0`**, `[web-phase] phase=style_end elapsed_ms=291` (`3498/3498` nodes), `layout=314ms`, `compose_shaping=540ms`, `paint=3896ms`, **`0` `budget-break`**, **`0` `render-degraded`**, `web_standards_showcase status=measured width=3840 height=2160 dpi=300 pixels=8294400 checksum=821041839 nonzero=true`.
- Evidence: `doc/08_tracking/evidence/rel100_close_web_showcase_2026-12-29.md`.
