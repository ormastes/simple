# Handover: four-config themes and renderer parity (2026-12-25)

The work moves to another host. This file says what is on `release/1.0.0`, what is not, and how to go on.
Hashes are commits of `ormastes/simple`. "Green" always names what was run.

## Goal

Liquid and glass, each light and dark. Six steps:

| Step | What | State |
|---|---|---|
| 1 | Professional themes and animation (CSS, JS) on Electron | Landed: PR #20577, merge `527bf0bf002c`. Status: verification-pending |
| 2 | The owner checks the look | OPEN: not answered yet |
| 3 | Same pages on the Simple web renderer, CPU and Vulkan, compared with Electron | In progress: renderer branch tested alone, not on the release |
| 4 | Window manager on a desktop host: windows, scroll, button, text box | Code exists, full program never built |
| 5 | Window manager on CPU only | Not started as a check |
| 6 | SimpleOS window manager in QEMU, whole check | Parts are done, no boot used yet |

## Step 1: what landed

- Themes `liquid_light`, `liquid_dark`, `glass_light`, `glass_dark`; families `liquid` and `glass`; bridge and motion scripts.
- Two reviewers scored them against `THEME_SCORE_SHEET`: 99/99/97/97 and 95/95.5/95/95.5. The 90-point floor must hold.
- Edit only `tools/theme-four-config/tokens.js` and `defaults.tpl.css`. Then run `gen_base.js`, `gen_widgets.js`, `gen_design.js`,
  `sync_static_tokens.js`, `contrast.js`, regenerate the four snapshots natively, and run `verify_snapshots.js`.
- PR #20577 was merged while its required check was still running on the final head. The last run with step results was on an
  earlier head: all green except the stale-base step.
- Not run on the final head: `simple_gui_liquid_theme_rendering_spec`, `draw_ir_v2_v3_pixel_parity`, `event_ancestry`, the live
  `electron_app_run_test`.
- Red, and red on the release before too: `css_liquid_theme_e2e_spec` (4 issues in `config/themes/families/aqua/shape.css`),
  `web_wm_modern_shell` (61 entries, no fault record yet).
- Open proposal: white switch knob in liquid dark, `7b104ec79f8ce` (recommended).

## Step 3: renderer

Head of the tested line: `dc62f4e756155`, 545 commits ahead of the release, 722 files.

| Lane | Passed | Notes |
|---|---|---|
| CPU | 770 of 820 | no crash |
| Vulkan (llvmpipe) | 783 of 818 | no crash; 0 to 302 px differ from CPU |

These ran on that head plus local compiler patches, NOT on a merge with today's release.
Against Electron: 94 small pages, 31 identical, 17 with a difference above 8 levels. Theme pages differ by 4,118 to 49,174 px.
Load animations all fail, because the pages already differ at rest. Pixel equality is NOT reached.

Not run: the 70 layout comparisons, window manager pages on Vulkan, the event tests.

Fixes on top of that head:

| Fix | Commits | Proven | Not proven |
|---|---|---|---|
| Textarea placeholder, page opacity, text over a fixed box | `357ecdd40b44a`, `12095992d777f`, `5f9375a45160c` | rules: old 13 of 23 fail, new 51 of 51 pass | no page drawn |
| Raster lane: tile axis, shared styles, SVG data pictures | `026a44291927d` | tile axis 4 of 4 | painter and lane choice not compiled |
| Glass shadow under its own panel | `dff7d1b4c2177` | 443 px wrong before, 0 after, without the engine; 14 of 15 examples | painter not run; one edge example changed and not rerun; two shadows up to 16 levels off |

Both raster/glass builds need more than 16 GB or a warm cache.

### Merge order

1. Release tip. Themes are already in it: for every path of PR #20577 keep the release version.
2. Renderer `dc62f4e756155` with the fixes above. Land it as new commits on the release tip, not as the old history.
3. Caret `8e02bbcfa5a6a`: must be in before the renderer lands. Its run never finished (needs a cap above 22.8 GB).
4. Glass `e3dbcb64c577f`. Its merged build was never started. Clip fix and `e29187dcdb895` go together, never one alone:
   16 of 21 clip examples pass without it, 21 of 21 with it.
5. Layout `bfd6d9b02ab0e`; then `c142330e2b0a4`, `825eab4c77287`, `63d25cf76d61f`.
6. Host window manager `6bd25bf714e3b`; then `7a71081c35e06`, `a14ff3df00f0c`.
7. Next round: fonts up to `272fbe6dcb4be`, colour tables `b70206d44c13c` (`engine.spl` not compiled), light layers `9a28a86a763b5`,
   radius `52ef4a779ea3f`, hover `25a84db1b1fd0`.

Traps in the renderer merge:

- `draw_ir_adv.spl`: git takes the line `val shaped = engine2d_draw_ir_shadow_knockout_pixels(` without a conflict. Put back
  `eng.draw_image(kx, ky, kw, kh, engine2d_draw_ir_shadow_knockout_pixels(`.
- The clip and its callers must come from the same side. Mixed, one picture is freed twice or left behind.
- Glass adds a hidden second free of `knockout_post`. Keep glass's `helpers/plain_colour_box.spl`.
- `config/build/carbon_lib_packs.sdn` conflicts at nearly every release move: take the release table, add our bumps, reseal.
- The Rust seed cannot parse a parameter named `skip`.

### Conflict to solve first: two animation engines

A trial merge of `5f9375a45160c` into release `ee5e1e0729897` (2026-12-25) showed that the release has gained script animations
(`element.animate`, `document.timeline`) since our branch started. They change the same functions as our CSS transitions and
animation lists. This is why the renderer has not landed. Nothing of the trial was committed, compiled or run.

Keep both features. Taking one side of a conflict block removes the other feature.

| File | Release side | Our side |
|---|---|---|
| `style/animation.spl`, `BrowserCssAnimationInstance` | `script`, `direction`, `fill_mode`, `rate`, `due_ms` | `list_index`, `transition` |
| `simple_web_html_layout_renderer.spl` | one animation per element, then script animations on top | several animations per element, then transitions; `animation_layout_required` replaces the scan |
| `simple_web_html_layout_renderer_compose_support.spl` | skips script entries in the target table, schedules them | key includes the list position, schedules transitions |
| `browser_session_runtime.spl` | `_sync_script_animations`, `waapi_*` state, `script_instances` | interaction state (hover, focus), host CSS |
| `browser_session.spl` | `fired_animation_end_keys` is a `Dict` | it is a list; adds `layout_pass_count` |
| `script/layout_readback.spl` | percent transforms, transform bounds of one box | transforms of all ancestors, transition property list |
| `style_block_parse.spl` | transforms parsed into `CSSValue.Transform` | function and shadow lists kept as text |

Points to check, from reading only:

- The target table must skip both script entries and transitions. The end-event key must stay unique for both kinds.
- The release scan that our `animation_layout_required` replaces also marks `__simple_waapi_` entries. Our flag must cover them.
- Script animations must still apply after CSS animations, in list order.
- Run the release's script animation specs and our transition and animation specs on the merged tree.

The files are under `src/lib/gc_async_mut/gpu/browser_engine/` and `src/lib/gc_async_mut/web/`. The painter conflicts
(`draw_ir_adv.spl`, `draw_ir_box_effects.spl`) are separate; their traps are listed above.

Do not land: `0a590e063100c`, `e95255979bc8a`, `265533d6df455`, `99348d8388581`, `cdef7e448a783`, `afdd5dbac67d5`, `fd18b1c575881`.
Not before their own examples ran: `d9d43e81c16cc`, `008ddd4bd2d4b`.

## Steps 4 to 6

- Desktop host: head `6bd25bf714e3b`. Presenter spec 5 of 5. The full program needs a cap of about 48 GB and 72 GB of free RAM.
  Tests `f11` and `page` cover the whole screen: ask the owner for a time first.
- SimpleOS: partial and full repaint now use one blend rule (with `e29187dcdb895`), 0 px difference in software and on the bare-metal
  test surface; not run in a kernel. Heap report `4f4efef7ebcb5` 9 of 9. Up to 3 boots are approved and unused.
- Changes to `src/os`, `examples/09_embedded/simple_os`, `src/app/browser` are approved for this theme work only, with the
  `Allow-Frozen-Legacy-Update` trailer and a forward port. 93 changes, 25 ported so far.

## Compiler rc.71 on Windows

- `simple run` and `simple test` corrupt arrays on `a[i] = v`. Use native builds for evidence.
- A native spec program can exit 0 with failed examples. Read the result lines.
- The renderer build needs about 25 GB. rc.71 also needs local source patches, which are never committed.
- A parser crash with 0xC0000005 is random: retry once.
- Newer release candidates may not need any of this. Try one first on the new host.

## Where the unlanded work is

The commits above were made on the old host. Check each with `git cat-file -t <hash>` after a fetch. If one is missing, copy the
folder `handover-20261225` from the old host. It holds:

- the list of lanes, a git bundle with their commits, and patches of uncommitted edits;
- the detailed notes (results, merge notes, score sheet, forward ports);
- a folder `private`. Its contents need the owner's decision and must not be pushed or described in public.

## Questions for the owner

1. Is the final look accepted, and the white switch knob?
2. The held item in the `private` folder: how to publish it?
3. When may the window manager tests cover the whole screen?
4. SimpleOS: draw a mouse pointer, connect the clock, let close and minimise act on release? (recommended: yes to all)
5. May the SimpleOS check accept a partial redraw, once SimpleOS reports only windows it really repainted?
6. May the 16 CUDA and oneAPI names go on `designed_c_only_allowlist`? Branch head `2f3cfdb3d6a58`; no pull request until answered.
7. Theme identity check: use the source hash and refuse on mismatch? (recommended)
8. Is a PC with a newer graphics card available for real Vulkan speed?

## First steps on the new host

1. Fetch `release/1.0.0`, read this file, copy the `handover-20261225` folder.
2. Check for an open or merged pull request from `work/rel100-theme-renderer-land-20261225`.
3. If there is none, do merge steps 1 to 3, solve the animation engine conflict (see step 3 above), and build one program with
   all renderer specs.
4. Compare failures with the tables above, then the pages with Electron 42.5.0.
5. Go on with glass, layout and the window manager.
