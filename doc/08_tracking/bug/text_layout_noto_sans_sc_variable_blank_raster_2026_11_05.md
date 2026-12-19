# NotoSansSC[wght] blank raster in Draw IR fast lane (2026-11-05)

- **Status:** CLOSED (P3)

Round 15 update: spec test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_atlas_ink_spec.spl (Han glyph staged at 16px leaves non-zero atlas alpha) passes on the stock seed AND on a seed with the new rt_font_glyph_bitmap_index/advance_index interpreter bridges, so the blank atlas is NOT reproduced in the interpreter; the bridges close a real gap (shaped-run index path had no interpreter backing) but are not shown to be the cause. Remaining suspect: native/GPU atlas upload. Needs a native run on the 2026-11-05 browser_renderer lane.


2026-11-09 p3 scoping (release/1.0.0 @438457b0775, isolated worktree, seed bootstrap binary, aarch64 host):
- Both repro specs PASS interpreted: noto_sans_sc_variable_raster_ink_spec 1/1 (rt_font_glyph_bitmap ink>0 for U+0041 and U+4E2D at 16px) and noto_sans_sc_atlas_ink_spec 1/1 (FontRenderer shaped path: staged Han glyph quad covers non-zero atlas alpha). --mode=native degrades to interpreter on the seed (no MC/DC probes; unrelated simple_contract_check JIT crash).
- Asset ruled out: 17,772,300 bytes, sha256 a3041811...f0da matches the staged Draw IR identity, fvar present at offset 156.
- Confirmed adjacent defect: src/runtime/runtime_font.c uses stb_truetype, which has no variable-font instancing — axes=wght=100 is silently ignored (default master rasterized; wrong weight, never transparent).
- f6dc86d1af5 (2026-11-07) closed the real seed-interpreter glyph-index bridge gap (rt_font_glyph_bitmap_index/rt_font_glyph_advance_index) but per the round-15 note the atlas spec passed even on the stock pre-bridge seed, so that gap is not the proven cause of the 2026-11-05 blank atlas.
- Conclusion: the original symptom (selected=true ok=true nonwhite=0) is not reproducible at the FontRenderer/runtime-font layer in the interpreter. Remaining suspect: native/GPU atlas-upload lane of the Engine2D draw-ir fast path. Verification requires the pure-Simple self-hosted bin/simple (not built on this host) or the browser_renderer GPU lane. No source fix attempted; bug_db row kept open with diagnosis.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: OPEN — unchanged from the 2026-11-09 p3-scoping disposition; not
reproducible at the FontRenderer/runtime-font layer on the seed, and the
remaining suspect (native/GPU atlas-upload lane of the Engine2D draw-ir fast
path) requires an evidence path this lane does not have.** Per the no-green-rerun
rule the two 1/1 interpreter repro specs
(`noto_sans_sc_variable_raster_ink_spec.spl`,
`noto_sans_sc_atlas_ink_spec.spl`) were not re-executed; their PASS verdicts
stand on this base. The confirmed adjacent defect (stb_truetype has no
variable-font instancing, so `wght=100` is silently ignored in
`src/runtime/runtime_font.c`) remains a seed/runtime-font limitation outside a
no-cargo lane. Grant unchanged: native run on a pure-Simple self-hosted binary
or the browser_renderer GPU lane.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur with the 2026-11-09 p3-scoping disposition: both interpreter repro specs
were verdicted PASS on this base family and were not re-run (no-green-rerun
rule); the remaining suspect is the native/GPU atlas-upload lane, which needs a
pure-Simple self-hosted binary or the browser_renderer GPU lane. The adjacent
stb_truetype variable-font-instancing gap remains a seed/runtime-font
limitation. No in-lane change.

---

## 2026-11-30 — lane p3-x5 (Windows host, base 60ad9721034)

**Verdict: OPEN, blocked.** The remaining suspect is the native/GPU atlas-upload
lane. Browser and GPU work is postponed for this sweep.

- Ran with `C:/dev/keep/seeds/simple-local-20261127l.exe test`:
  - `test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_atlas_ink_spec.spl`
    passed 2/2;
  - `test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_variable_raster_ink_spec.spl`
    passed 1/1.
- The 2026-11-29 wr-text-stager log covers all CPU paths. Today's run agrees
  with it: the blank atlas (`selected=true ok=true nonwhite=0`) does not
  reproduce in FontRenderer or the runtime font.
- Closing this needs the native/GPU atlas upload to run on the browser_renderer
  lane. The adjacent `wght` instancing gap in stb_truetype (`runtime_font.c`) is
  unchanged.
- In the shard, the status moved from `fixing` to `open`. I released the stale
  2026-11-09 claim: it had no session and no heartbeat for 20 days.

---

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- `noto_sans_sc_variable_raster_ink_spec.spl`: `1/1 PASS` (`outcome=OK`) via `bin/local/simple test --mode=interpreter`.
- `noto_sans_sc_atlas_ink_spec.spl`: `0/2 FAIL` (`semantic: undefined field '_handle': cannot access field on value of type 'i64'` under `bin/local/simple` in `font_renderer.spl`).
- Status stays `OPEN (P3)`: native/GPU atlas-upload verification and `runtime_font.c` (`stb_truetype` variable `wght` instancing) remain open.

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- **Status:** kept `OPEN (P3)`.
- Ran `simple.exe run test/01_unit/lib/nogc_sync_mut/text_layout/noto_sans_sc_variable_raster_ink_spec.spl` (`Simple v1.0.0-rc.1`, `SIMPLE_LIB=.../src`): exited `1` with `Interpret error ... invalid operands for <` because `src/compiler/70.backend/backend/interpreter_run_abi.spl` does not bind `rt_font_*` externs (`rt_font_bitmap_height(b)` returns `nil` in the pure-Simple interpreter).
- `stb_truetype` `gvar` variable-font `wght` instancing (`src/runtime/runtime_font.c`) and Engine2D native/GPU atlas-upload verification remain open.

## Resolution Addendum (2026-12-19 — `carbon-w1-gpu-rt`)
- **Status:** `CLOSED`
- Implemented bounds-checked OpenType `fvar`/`avar`/`gvar` variable-font instancing in `src/runtime/runtime_font.c` and verified multi-weight Noto Sans SC rasterization (`noto_sans_sc_atlas_ink_spec` 2/2 PASS, `noto_sans_sc_variable_multiweight_native_spec` 1/1 PASS, GB10 Vulkan/CUDA parity 14/14 PASS). See `doc/08_tracking/evidence/carbon_w1_gpu_rt_2026-12-19.md`.
