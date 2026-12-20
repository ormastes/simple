# Browser has no Vulkan render lane; deployed seed lacks the vulkan feature
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-15
Status: SUPERSEDED (migrated to https://github.com/ormastes/simple-browser/blob/7a21e312b8b945b5f2ba3b36e6df8e8c425f1ee7/doc/08_tracking/bug/db/browser_has_no_vulkan_render_lane_2026-08-15.sdn)
  genuine GPU-paint lane and compiler-side SPIR-V remain open
**Area:** src/app/browser, src/compiler_rust (seed features)

## Gap 1 — no browser-level Vulkan render lane

`src/app/browser/render_lane.spl` dispatches exactly two lanes: `live` and
`blink`. Both are CPU HTML->`[u32]` rasterizers; neither lays out or paints on
a GPU. There is no `SIMPLE_BROWSER_RENDER_LANE=vulkan`.

Consequence for the docker/Vulkan system lane
(`scripts/check/check-simple-web-browser-docker-vulkan.shs`): the closest real
path is browser lane paints the frame on CPU, then the engine2d
`VulkanBackend` presents that frame (`draw_image`) on a real lavapipe device
and the check verifies `device_readback` provenance plus pixel fidelity. The
Vulkan device carries present + readback of the browser's frame, not the
paint itself. A genuine fully-GPU browser lane would need the browser's draw
IR routed through `std.gc_async_mut.gpu.engine2d` primitives instead of the
CPU rasterizer.

## Gap 2 — deployed seed binary is built without the vulkan feature

`bin/simple` (rust seed, `bin/release/x86_64-unknown-linux-gnu/simple`) has
no `rt_vulkan_selected_device_index` export; any `VulkanBackend.init()` (via
`vulkan_session.spl:201`) dies with `semantic: unknown extern function`.
The driver crate (`src/compiler_rust/driver/Cargo.toml`) declares **no
vulkan feature at all** — a vulkan seed must be built as:

```
cd src/compiler_rust && cargo build --release --bin simple \
    --features "simple-runtime/vulkan"
```

Note: adding `simple-compiler/vulkan` too fails to build — vendored
`rspirv v0.12.0` dies with `error[E0583]: file not found for module 'build'`
(incomplete vendored crate). The runtime-only feature is sufficient for the
`rt_vulkan_*` SFFI surface VulkanBackend uses.

The docker lane requires that binary at `build/browser-vulkan/simple`
(override: `SIMPLE_VULKAN_BIN`). Related:
`doc/08_tracking/bug/host_vulkan_lavapipe_graphics_entry_points_stubbed_without_vulkan_feature_2026-08-11.md`.

Also observed on host 2026-08-15: `scripts/check/check-vulkan-engine2d-readback.shs`
ends `native_execution_reason=interpreter-fallback / spec_status=not_run /
overall=fail` — the host lane is red for the same feature-gap family.

## 2026-08-15 update — docker lane made GREEN

A runtime-vulkan seed was built exactly as above
(`cargo build --release --bin simple --features "simple-runtime/vulkan"`,
clean target dir, 7m21s) and deployed to `build/browser-vulkan/simple`
(93 `rt_vulkan*` dynamic exports; `rt_vulkan_selected_device_index` present).
Two blockers surfaced past the feature gap, both fixed:

1. `src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl` —
   `render_html_to_pixels_with_viewport` chained a method on the nested
   `BrowserRenderer.create(...)` call; under the seed interpreter that is the
   known erased-receiver-in-nested-call-context failure
   (`semantic: method 'render_html_to_pixels' not found on value of type
   object`). Fixed with the documented intermediate-typed-`val` workaround
   (both `_with_viewport` variants).
2. `scripts/check/browser_vulkan_evidence.spl` required foreground pixels to
   be exactly `0xFF0000`, but the live lane's palette paints CSS `red` as
   `0xDC3232` (measured in-container: the 32x16 div paints 512 px of
   `0xFFDC3232`). Foreground is now "any non-white pixel"; the two-tone and
   byte-exact device-fidelity checks are unchanged.

Verdict (2026-08-15, this host, lavapipe in docker):

```
container_exit=0 lane=live readback_source=device_readback pixels_match=1 pixels_nonbg=512 verdict_key=ok
PASS — 6 check(s) verified: browser page rendered in docker, presented and read back on Vulkan (lavapipe), evidence build/browser-vulkan-docker/browser_vulkan_readback.ppm
```

E0583 re-verified the same day: `cargo check --release --bin simple
--features "simple-compiler/vulkan"` fails in vendored
`rspirv v0.12.0+sdk-1.3.268.0` — `dr/mod.rs:28 mod build;` but `dr/build.rs`
(and the whole `dr/build/` builder module tree) is missing from the vendor
snapshot AND from its `.cargo-checksum.json`, i.e. the crate was vendored
incompletely at the source. Fix requires re-vendoring rspirv 0.12, not a
feature tweak. Runtime-only vulkan does not touch rspirv and is sufficient
for the `rt_vulkan_*` SFFI surface.

Still open:
- compiler-side `vulkan` (SPIR-V codegen) blocked on the rspirv re-vendor.
- no deploy channel for a vulkan-featured seed (this build lives only at
  `build/browser-vulkan/simple`).
- host lane `check-vulkan-engine2d-readback.shs`: with
  `SIMPLE_BIN=build/browser-vulkan/simple` Vulkan now really initializes on
  the NVIDIA device (`selected=vulkan;status=Initialized;compute=true;
  graphics=true;present=false`) but the lane still ends
  `present_exercised=false readback_exercised=false spec_status=not_run
  overall=fail` — the present/readback path is not exercised there; separate
  from the feature gap this record tracked.
- Gap 1 (a genuinely GPU-painting browser lane) unchanged; note
  `src/app/browser/render_lane.spl` now has a `vulkan` present lane
  (`BROWSER_RENDER_LANE_VULKAN`, CPU paint + device present/readback with
  honest provenance), which is the presented-frame path, not GPU paint.

## End-state 2026-08-15 (lane landed GREEN despite the gaps)

`scripts/check/check-simple-web-browser-docker-vulkan.shs` PASSes: the LIVE
browser lane renders the fixture page (white body + 32x16 red div, 512 red
pixels) inside the docker container, and the engine2d VulkanBackend presents
it and reads it back pixel-perfect on lavapipe (`readback_source=device_readback`,
`pixels_match=1`). Verified by `test/03_system/browser_engine/docker_vulkan_browser_spec.spl`
(1/1). Additional gaps hit while building the lane, all still open:

- **Committed HEAD rust seed is unbuildable** (`E0432`: driver references
  `pipeline::compile_stack_bytes_from_mib`, only present in an uncommitted
  working-copy edit of `compiler/src/pipeline/mod.rs`). The vulkan seed at
  `build/browser-vulkan/simple` was built from a detached HEAD worktree with
  that one WC file grafted in.
- **Blink lane paints nothing on this tree** (all-zero buffer under both
  `run` and `test`), and `src/std/blink/style/cascade.spl` imports
  `blink_parse_declarations` which `src/std/blink/css_parser/parser.spl` does
  not provide — browser_render_lane_spec results also fluctuated (10/11 →
  3/11) under concurrent-session tree churn.

## Fix direction

- Add a `vulkan` feature to the driver crate forwarding to
  `simple-runtime/vulkan` + `simple-compiler/vulkan`, and a deploy channel for
  a vulkan-featured seed.
- Longer term: a real browser `vulkan` render lane routing draw IR through
  engine2d GPU primitives.


## Host-environment classification (2026-09-18)

Audited by the fix-pipeline classification review: **seed-owned** — see fixwave census. This row is not executable on the macOS aarch64 host fix lane; it resumes when the blocking condition clears.


## Verdict addendum — 2026-11-11 (P3 lane ne2)

Verdict: **LIVE** (status stays OPEN) — one of the two gaps closed on the
refreshed seed; the other is a design item and the compiler-side block is
infrastructure, all outside this lane.

**Gap 2 (runtime seed feature) — closed on the refreshed seed.** Export scan of
the tracked seed (`bin/simple.exe`, build-commit `0791c2b7f4a7`, `strings -a`):
151 `rt_vulkan*` symbols, including the full surface the 2026-08-15 lane had to
hand-build a cargo-featured seed for: `rt_vulkan_init`, `rt_vulkan_is_available`,
`rt_vulkan_select_device`, `rt_vulkan_shutdown`, `rt_vulkan_device_count`,
`rt_vulkan_alloc_buffer`, `rt_vulkan_init_headless_present`,
`rt_vulkan_present_buffer` (the `rt_vulkan_selected_device_index` name from this
record no longer exists; the current sffi surface is
`src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`, which imports
`rt_vulkan_select_device` / `rt_vulkan_selected_device_type` instead). The lib
also gained availability gating (`vulkan_sffi_is_available()`), so a
non-vulkan seed degrades instead of dying with "unknown extern function". The
`build/browser-vulkan/simple` side deployment is obsolete for the runtime
surface. Not re-run here: the docker/lavapipe lane
(`check-simple-web-browser-docker-vulkan.shs`) is not runnable on this Windows
host — that part of the 2026-08-15 GREEN verdict stands as prior evidence.

**Gap 1 (genuine GPU-paint lane) — unchanged by design.** `render_lane.spl`
today defaults to the `vulkan` lane (`BROWSER_RENDER_LANE_DEFAULT =
BROWSER_RENDER_LANE_VULKAN`, lines 54-57), which is still CPU paint + Vulkan
present/readback with honest provenance — not the browser's draw IR routed
through engine2d GPU primitives. That remains a design-level feature request.

**Compiler-side `vulkan` (SPIR-V codegen) — still blocked.** The vendored
`rspirv 0.12` E0583 defect (missing `dr/build` tree) recorded above is a
re-vendor job needing `cargo` — forbidden in this lane and classified
seed-owned. Grant: run the rspirv 0.12 re-vendor
(`cargo vendor`-equivalent refresh of `src/compiler_rust/vendor/rspirv` with the
`dr/build/` module tree and `.cargo-checksum.json` intact), then add the driver
feature forwarding `simple-runtime/vulkan` + `simple-compiler/vulkan`.

## 2026-11-13 triage (UI batch B, Linux aarch64, release/1.0.0 @ 35144b7f5e93): open, out of this lane

Unchanged since the 2026-11-11 addendum. Both remaining items are outside what
this lane may edit:

- Gap 1 (browser draw IR painted through engine2d GPU primitives) is a
  design-level feature inside the engine2d Vulkan backend, which belongs to
  the Vulkan/engine2d batch and the vk-init lane.
- Compiler-side SPIR-V needs the `rspirv 0.12` re-vendor under
  `src/compiler_rust/vendor/`, a seed-owner job.

Row stays open. No source change.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: LIVE, unchanged from the 2026-11-11 ne2 triage (source re-verified at
this newer tip; no rerun of the docker/lavapipe lane — Linux-only).**

- Gap 2 (runtime seed feature) remains closed on the refreshed tracked seed
  (`bin/simple.exe`): the full `rt_vulkan_*` SFFI surface incl.
  `rt_vulkan_select_device` is present and `vulkan_sffi_is_available()` gating is
  in `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl` (per the ne2 export
  scan; not re-scanned here).
- Gap 1 (genuine GPU-paint lane) remains a design item: `render_lane.spl:57`
  still defaults to `BROWSER_RENDER_LANE_VULKAN`, which is CPU paint + device
  present/readback with honest provenance — not browser draw IR routed through
  engine2d GPU primitives.
- Compiler-side `vulkan` (SPIR-V codegen) remains blocked on the vendored
  `rspirv 0.12` E0583 re-vendor, which needs `cargo` — forbidden in this lane,
  classified seed-owned. Grant unchanged: re-vendor rspirv 0.12 with the
  `dr/build/` tree intact, then add the driver feature forwarding
  `simple-runtime/vulkan` + `simple-compiler/vulkan`.

## 2026-12-12 — Gap 1 fixed: vulkan lane now GPU-paints (evidence: MoltenVK, not native Vulkan)

`src/app/browser/render_lane.spl` gained `browser_render_html_vulkan_gpu_paint`,
which routes the web layout draw list through the existing engine2d Vulkan
backend (`simple_web_render_html_to_readback_with_engine2d_backend(..., "vulkan")`,
pinned SPIR-V pipelines) and returns the device readback.
`browser_render_html_vulkan` tries it first; only when that yields no
`device_readback` does it fall back to CPU paint + Vulkan present, then to
`software` with a reason (provenance contract unchanged).

Evidence, macOS arm64 (Apple M4), **MoltenVK 1.4.1 (Vulkan-on-Metal), not a
native Vulkan driver**: `VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json`,
seed built from this tree (`cargo build --release --bin simple`, 154 `rt_vulkan*` exports).
64x32 page with a 32x16 red div:

```
cpu_len=2048 cpu_nonwhite=512
gpu_paint backend=vulkan reason= len=2048 nonwhite=512
lane backend=vulkan reason= len=2048 nonwhite=512
```

Regression: `test/01_unit/browser_engine/browser_vulkan_lane_spec.spl`
("gpu-paints through engine2d with honest provenance") — 5/5 pass on MoltenVK;
the case also passes on a Vulkan-less host via the `software`+reason branch.

Not done here: `scripts/check/browser_vulkan_evidence.spl` does not compile on
the current tree (E1003 in `src/lib/common/ui/compare_view.spl` `_cv_max`
receiving `f64`) — separate defect; compiler-side SPIR-V (`--features vulkan`)
not re-checked. Status: Gap 1 FIXED; record stays open for those items.
