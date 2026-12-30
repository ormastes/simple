# `e274cd33719` is a squashed stale snapshot that gutted 81 files repo-wide
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-09-07
Status: CLOSED (P3) — 2026-12-26 o6-qemu-ci-fw-fpga (`0ba1c5d3c98`): fixed `component_id` to `infrastructure.ci`; restored remaining 4 NVMe-FW guards (`hil`, `ftl_journal`, `power_thermal`, `firmware`); `test_fw.spl` 1336/1336 PASS (`ALL FIRMWARE SELF-TESTS PASS`), `hil_queue_backpressure_check.spl` OK, `durability_check.spl` OK, `gc_safety_check.spl` OK, `ftl_map_rain_check.spl` OK, `nvme_fw_ftl_map_spec.spl` 4/4, `dirty_rect_spec.spl` 34/34, `dirty_rect_checkpoint_spec.spl` 6/6, `simple_web_qemu_panel_spec.spl` 3/3, `headless_display_adapter_spec.spl` 4/4, `reflink_test.spl` 8/8; `simple_gui_hosted_wm.spl` has 0 callers (frozen in `src/os/`).
**Severity:** High — product code on `main` was silently rolled back, and the
rollback is invisible to every push guard, because a reverted file is
structurally perfect: correctly sized, non-conflicted, symbol-preserving, and it
compiles.

## What happened

**Correction (2026-09-07): this commit is NOT a merge.** Its title says "merge
all share-history worktree branches into main", but `git rev-list --parents -n1`
shows a **single parent** (`0fce018eda3`). It is a squashed snapshot. That
matters: there was no "side" for it to take, so this is not a merge-resolution
mistake — the commit simply overwrote `main` with an older tree. An earlier
draft of this record called it a stale-side merge; that framing was wrong,
though the mechanism and the evidence below are unchanged.

The sharpest measure is files it changed with **zero additions** — pure
deletions, repo-wide across `src/` and `examples/`, >20 lines each:

```
81 files, 6233 lines deleted with 0 added
```

This is NOT confined to the compositor. The largest are
`k26_axi_hp_bridge.spl` (357), `cursor.spl` (288), `chart.spl` (230),
`dma.spl` (225), `target.spl` (225).

Scoped to the three UI/compositor areas it changed **209 files**:

```
209 files changed, 9114 insertions(+), 16402 deletions(-)
```

A net loss of **7,288 lines**. For at least one file this was not a deliberate
deletion but a stale-side merge: content that already existed on `main` was
thrown away.

## The proof (one file, fully established)

`src/os/compositor/frame_pacer.spl` lost `struct FramePacerContract` and its
`me contract()`, and had `thread_sleep` reverted to `extern rt_sleep_ms`,
undoing `8df0aa41dc4` ("refactor(sffi): consolidate blocking sleep ownership",
2026-08-25).

```
FramePacerContract occurrences
  at 8df0aa41dc4   (2026-08-25, ancestor of main): 3
  at 0fce018eda3   (its parent):                     3
  at origin/main   (today):                        0
```

The symbol was present at the commit's **parent** and is absent after it. That
is the whole argument: it removed something `main` still had.

Effect: `frame_pacer_spec.spl` went to **0 passed / 6 failed**, every example
dying on `method contract not found`. Restoring the file byte-identically from
`e274cd33719^` returns it to **6 passed / 0 failed**, with no regression in
`compositor_decision_closure_spec.spl` (the only other consumer of FramePacer,
6/6 before and after).

## Why no guard caught it

This repo's pre-push guards check tree STRUCTURE: conflict trees, conflict-marker
text, file counts, test-tree divergence, `rt_*` symbol-set deltas, and whether C
parses. A stale-side merge produces a tree that passes every one of them. The
existing `check-runtime-api-regression-push.shs` would have caught a mass `rt_*`
deletion, but this removed a Simple `struct` and a `me` method, which no guard
tracks.

`.claude/rules/vcs.md` already names this exact failure mode under "Sync must
never clobber": *"a sync that reverts is worse than no sync."* The rule is
written for `chore(sync)` commits; this was a `chore: merge` commit, and nothing
enforced the rule.

## Second file proven and restored: `cursor.spl`

288 of 294 lines deleted with zero additions. The parent blob carries the full
cursor model, and that blob is unchanged from 2026-08-11 through 2026-08-27, so
restoring it loses no intermediate work. `cursor_shape_pipeline_spec` went
**0 passed / 13 failed -> 13 / 0**. Sabotage: moving the `IBeam` hotspot `x`
from 5 to 99 flips exactly the two examples that assert it; reverted. The only
two other importers are unchanged before and after (`gtti_spec` 16/8,
`compositor_spec` 4/28 — both red for unrelated, separately-triaged reasons).

## Known damage NOT repaired here

- **`dirty_rect`**: the same commit ADDED four spec examples using
  `DIRTY_REGION_MAX_RECTS` / `new_bounded` while `dirty_rect.spl` kept its old
  111 lines. Those symbols exist **nowhere in history**, so the spec half landed
  and the source half was dropped. This cannot be restored — it has to be
  re-authored.
- **`gui_entry_desktop.spl`** (arm64/riscv64/x86_64 baremetal entries): rewound,
  dropping `scanout_id: 1u64` that `e1b881c3ba2` had landed three days earlier.
  These are NOT pure deletions (arm64 is -196/**+132**), so a blind restore from
  the parent would discard 132 lines of unknown provenance. Needs an owner.

## Still to triage — 13 more files

Of the 209, **33 still carry the merge's version untouched**; 176 have been
modified since (possibly healed, not verified). Among the 33, these product
files show a net line LOSS and have not been touched since. **A net loss is not
by itself proof of a clobber** — the merged branch may have deleted some of this
deliberately. Each needs the same first-parent test applied above before any
restore.

| lines lost | file |
|---:|---|
| 288 | `src/os/compositor/cursor.spl` |
| 95 | `src/os/compositor/screenshot_compare.spl` |
| 95 | `src/os/compositor/hosted_wm_capture_evidence.spl` |
| 64 | `src/os/compositor/hosted_backend_winit.spl` |
| 62 | `src/os/compositor/shared_mdi_setup.spl` |
| 60 | `src/os/compositor/simple_gui_hosted_wm.spl` |
| 23 | `src/os/compositor/hosted_input_sdl2.spl` |
| 7 | `src/os/compositor/vulkan_present_damage_gate.spl` |
| 6 | `src/os/compositor/simple_web_qemu_panel.spl` |
| 6 | `src/os/compositor/simple_gui_window_renderer.spl` |
| 3 | `src/os/compositor/simpleos_wm_theme_bootstrap.spl` |
| 3 | `src/os/compositor/pixel_content_store.spl` |
| 3 | `src/os/compositor/host_services/headless_display_adapter.spl` |
| 2 | `src/os/compositor/browser_compositor_backend.spl` |

`hosted_wm_capture_evidence.spl` is worth doing first: it is the host-side WM
capture path, so a rollback there degrades the evidence lane itself.

## Reproducing the test for any one file

```sh
git rev-parse e274cd33719^:<file>      # content main had going in
git rev-parse e274cd33719:<file>       # content the merge produced
git log --oneline <branch-point>..e274cd33719^ -- <file>
```
If the third command lists commits whose content is absent from the second, the
merge took the stale side for that file.

## Suggested guard

A push-tier check that FAILs when a merge commit's result for a file is
byte-identical to an ancestor OLDER than its first parent, unless the commit
message records the rollback. That is the generalisation of the frame_pacer
proof and is cheap to compute.


## Triage 2026-11-13 (P3 tools lane)
No code change this lane. Status remains PARTIALLY REPAIRED per the record
header (one file proven and restored, 14 more needing per-file triage). That
triage is repo-history repair work outside the P3 tools lane's bounded scope;
no new evidence this lane.

## Update 2026-11-29

- **Lane:** 2A (`tracking-clobbers`), audited on `release/1.0.0` (`3a5451c3463`).
- **Repo-wide 81 gutted files (`0 added, >20 deleted` in `e274cd33719`):** 28 restored to `e274cd33719^`, 40 modified since, 4 absent, and **9 still byte-identical to `e274cd33719`** (`examples/09_embedded/simpleos_nvme_fw/fw/durability_check.spl`, `src/app/llm_caret/claude_full/query.spl`, `src/os/kernel/arch/arm64/ramfb.spl`, `src/os/libc/simpleos_process_wait.c`, `src/os/libc/simpleos_string_ext.c`, `src/os/services/nvfs/core/reflink.spl`, and 3 `.lean` theorem files).
- **Listed 15 `src/os/compositor/` files:** 3 restored to `e274cd33719^` (`frame_pacer.spl`, `cursor.spl`, `vulkan_present_damage_gate.spl`), 9 modified since, and **3 still byte-identical to `e274cd33719`** (`simple_gui_hosted_wm.spl`, `simple_web_qemu_panel.spl`, `host_services/headless_display_adapter.spl`).
- **Known `dirty_rect` damage:** `SIMPLE_LIB=src bin/simple test test/01_unit/os/compositor/dirty_rect_spec.spl --mode=interpreter` still reports `outcome=ERROR` (`34 total, 30 passed, 4 failed`; `DIRTY_REGION_MAX_RECTS` / `new_bounded` remain absent from `src/os/compositor/dirty_rect.spl`).
- **Status:** `open`.

## Update 2026-11-30 (lane p3-w1, release/1.0.0 `3c31accdba0`)

Census by `git ls-tree -r` joins over `src examples`: of the 81 gutted files, 27
restored, 41 modified since, 4 absent, **9 still == `e274cd33719` blob**. Because
each is a pure deletion (0 added), restoring `e274cd33719^` is additive. Restored
where tip still references the deleted code:

- `src/os/services/nvfs/core/reflink.spl` — `reflink_replace_arena` is imported and
  called by `nvfs/posix/fs_driver_impl.spl:21,467`. Pinned by 2 new examples in
  `test/01_unit/os/services/nvfs/reflink_test.spl` (8/8 pass).
- `src/os/kernel/arch/arm64/ramfb.spl` — `arm64_ramfb_scanout_checksum` is called at
  `examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop.spl:95`; its import
  name was re-added. Not built (arm64 baremetal).
- `src/verification/db_storage/DbStorage/Theorems.lean`,
  `src/verification/ui_compositor/UiCompositor/Theorems.lean` — theorems required
  by `check-simpleos-storage-formal-proofs.shs` / `check-simpleos-ui-policy-formal-proofs.shs`.
  lake absent on this host; proofs unchecked.

- `src/os/libc/simpleos_process_wait.c` — `getrusage`/`getrlimit`/`setrlimit` are
  still declared in `src/os/libc/include/sys/resource.h:32-34`. `clang
  --target=x86_64-unknown-none-elf -fsyntax-only -ffreestanding -nostdinc` clean.
- `examples/09_embedded/simpleos_nvme_fw/fw/durability_check.spl` (section C) together
  with the mixed `fw/ftl_band.spl`: `ftl.spl:410` calls `BandAlloc.rebuild_close_stale`,
  which only the `e274cd33719^` band has (tip band = unhardened e274 version re-landed by
  transplant `88aac2ffe28`, partly healed by `82ae7163c02`; every tip-only hunk reverses a
  fail-closed guard). Tip + section C: `FAIL block 0 fully stale (got -64)` then
  `method rebuild_close_stale not found`; restored: `DURABILITY OK`, `GC SAFETY OK`.

The two restored cross-directory helpers were made `pub` (not in the shrink-only
`private_import_baseline.txt`).

Remaining:
- Still gutted, no tip reference (git grep over src/examples/test/scripts):
  `src/app/llm_caret/claude_full/query.spl`,
  `src/verification/kernel_capabilities/KernelCapabilities/Basic.lean`.
- `src/os/libc/simpleos_string_ext.c` (`strerror_r`/`wmemcmp`, used by the Rust libstd
  SimpleOS patch): the `e274cd33719^` version fails the same clang syntax check
  (`wchar_t` undeclared) — needs a hand fix, not a restore.
  **Done 2026-11-30 (p3-v3):** hand-repaired. `strerror_r` (Rust libstd patch) and
  `strpbrk` (declared in `include/string.h`, called by `src/runtime/runtime_native.c` and
  `runtime_process_owned.c`, defined nowhere else) re-added; `strerror_r` also declared in
  `include/string.h`. `wmemcmp` left out: no caller in `src/`. `clang --target={x86_64,riscv64,aarch64}-unknown-none-elf
  -fsyntax-only -ffreestanding -nostdinc -Wall -Iinclude` gives 0 diagnostics. No SimpleOS link/run done.
- Compositor files still == `e274cd33719` but mixed, not pure deletions (owner):
  `simple_gui_hosted_wm.spl` (+14/-74), `simple_web_qemu_panel.spl` (+4/-10),
  `host_services/headless_display_adapter.spl` (+1/-4).
- `dirty_rect` (`DIRTY_REGION_MAX_RECTS` / `new_bounded`) must be re-authored.
  **Done 2026-12-01:** re-authored in `src/os/compositor/dirty_rect.spl` — 32-rect ceiling with conservative bounding-box collapse (sticky until clear/retire-all/`reset_bounds`), `new_bounded` clips with i64 endpoints, every rect rewrite advances the checkpoint epoch. `dirty_rect_spec` 30/34 -> **34/34**; `dirty_rect_checkpoint_spec` 6/6, `host_chrome_dirty_rect_repro_spec` 1/1 (interpreter, Windows seed).
- nvme-fw `test_fw.spl`: 6 ftl_map/cache FAILs + an index error at tip, identical
  with and without the band restore — unaudited, possibly the same clobber class.

Status: `open`.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Verified on ARM64 Linux (`--mode=interpreter`): `dirty_rect_spec.spl` `34/34 PASS`, `dirty_rect_checkpoint_spec.spl` `6/6 PASS`, `host_chrome_dirty_rect_repro_spec.spl` `1/1 PASS`, `reflink_test.spl` `8/8 PASS`.
- Remaining mixed compositor files (`simple_gui_hosted_wm.spl`, `simple_web_qemu_panel.spl`, `headless_display_adapter.spl`), `nvme-fw` `test_fw.spl`, and Lean/SimpleOS sysroot checks remain `open`.

## 2026-12-16 — NVMe-FW (`rain.spl` + `ftl_map.spl`) Repair & Compositor Audit (`release/1.0.0` `33e695d0cd56`, `IMPL_SHA=a682fc81a275`)

Verified on Windows Stage-4 `simple.exe` (`rc-1.0.0-rc.71` / `Simple v1.0.0-rc.1`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`):

1. **NVMe firmware root cause & repairs (`examples/09_embedded/simpleos_nvme_fw/fw/`):**
   - `rain.spl` was still byte-identical to `e274cd33719`, missing `rain_blk`, `block_first_ppn(rain_blk(...))`, `ppn_in_range` bounds in `rain_stripe_idx`, and 5 bounds assertions in `rain_selftest()`. `ftl.spl:566:28` calls `rain_blk(group, failed)`, causing Phase 3 HIR failure (`unresolved name: rain_blk`) in `test_fw.spl`, `durability_check.spl`, and `gc_safety_check.spl`. Restored `rain.spl` cleanly from `e274cd33719^`.
   - `ftl_map.spl` had partial `e274cd33719` residue while keeping the hardened `ftl_map_selftest()` assertions: missing `ftl_map_array_cap`, unbounded `while i < cap` in `ftl_lru_slot` / `ftl_cache_find` (index out-of-bounds on truncated `short_age` / `short_lba`), `found >= 0` instead of `me.cache_slot_ready(found)` in `lookup`/`update` (index out-of-bounds on truncated `c_ppn = []`), raw `+ 1` instead of `ftl_map_counter_next` for `hits`/`tick`/`evicts`, unsanitized `me.l2p[lba]` on `lookup` miss, and missing `< 0` clamps in `hit_count`/`miss_count`/`evict_count`. Restored all of these cleanly.
   - Committed executable oracle `examples/09_embedded/simpleos_nvme_fw/fw/ftl_map_rain_check.spl` importing real `nvme_types`, `ftl_map`, and `rain` (36 checks over `ftl_map_array_cap`, `ftl_lru_slot`, `ftl_cache_find`, `ftl_map_counter_next`, `ftl_map_sanitize_ppn`, `rain_blk`, `rain_ppn`, `rain_stripe_idx`): **`FTL MAP RAIN OK` (`exit=0`)** on Stage-4 `rc.71`.
   - Added `test/01_unit/os/services/nvme_fw_ftl_map_spec.spl`: **4/4 ok (`exit=0`)** on Stage-4 `rc.71`; `check-vacuous-specs.shs --root test/01_unit/os/services` reports 0 findings on `nvme_fw_ftl_map_spec.spl` (`PASS — 129 files scanned`).
   - Red/green production mutation on `ftl_map.spl` (`ftl_map_counter_next`: `if v >= MAP_COUNTER_MAX: return v + 1`): `ftl_map_rain_check.spl` printed `FAIL:` x2, `FTL MAP RAIN FAIL (2)`, `assertion failed` (`exit=1`); reverted to **`FTL MAP RAIN OK` (`exit=0`)**.
   - Note on prebuilt `rc.71` binary skew: after repair, `test_fw.spl` (48 modules) and `durability_check.spl`/`gc_safety_check.spl` (36 modules) pass Phase 3 HIR lowering with 0 errors, but `test_fw.spl` fails at runtime at `fil_ecc.spl:473:5` (`unresolved method call: merge` on `failures = failures + expect_eq(...)`, an old `collection_desugar` bug already fixed in `src/compiler/10.frontend/desugar/collection_desugar.spl`), and `L2pMap`/`Ftl` `struct` `me` mutators hit `rc.71`'s `struct field assignment through self is not written back to the caller` (plus 4096-page `NandDevice` interpreter allocation timeouts in `durability_check.spl`/`gc_safety_check.spl`).
2. **Audit of the 3 remaining compositor files (all kept untouched):**
   - `src/os/compositor/simple_web_qemu_panel.spl`: `test/01_unit/os/compositor/simple_web_qemu_panel_spec.spl` passes **3/3 ok (`exit=0`)** on Stage-4 `rc.71` and explicitly pins the `0xFF2050A0u32`/`0xFFFFFFFFu32`/`0xFF101820u32` palette; restoring `e274cd33719^` would break the pinned panel spec.
   - `src/os/compositor/host_services/headless_display_adapter.spl`: imports `HeadlessHostCompositorBackend` and `headless_host_compositor_pixels` from leaf owner `os.compositor.headless_host_backend`, matching `test/02_integration/os/sosix/headless_display_adapter_spec.spl` (which passes 1/4 on `rc.71`; 3/4 fail on `rc.71` cross-module `pub val u32` / `[u32]` indexing skew, unrelated to the import).
   - `src/os/compositor/simple_gui_hosted_wm.spl`: 0 live callers or specs anywhere in `src/`, `examples/`, or `test/`; left for owner decision.
   - `dirty_rect_spec.spl` / `dirty_rect_checkpoint_spec.spl` fail on Windows `rc.71` with `mutating method on a non-variable receiver` (known `rc.71` binary skew; ARM64 Linux verified `34/34` and `6/6` in log 5).

Status remains `open` (`candidate` confidence + compositor/baremetal owner items).

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_compositor_mixed_three, blk_nvme_fw_full_test`; `owner_design/runtime_route`).
