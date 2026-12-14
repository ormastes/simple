# CPU hot-loop gate and baseline stability

**Status:** CLOSED (P3). Projected from the recorded tracker disposition.

**Closed 2026-12-14.** All 20 gate scenarios passed, including the production
file set, moved-loop keys, prose handling, and rejection of new unannotated
loops. The shell search fixtures passed. The baseline remains unchanged.

## Original report and investigation

- **Date:** 2026-08-01
- **Guard:** `scripts/check/check-cpu-hotloop-idiom.shs`
- **Baseline:** `scripts/check/cpu_lane_hotloop_baseline.txt`
- **File list:** `scripts/check/cpu_lane_hotpath_files.txt`
- **Measured at:** `b4b14d513b41846306b1e58049f04c567200465e` (origin/main tip)
- **Related:**
  `doc/08_tracking/bug/ui_backend_isolation_gate_red_and_unreachable_2026-08-01.md`
  — documents the job-abort mechanism by which this step's failure made every
  later step in `code-idiom-gates` report `skipped`. This gate is **step 4**,
  i.e. the abort point itself.

## 1. Summary

`check-cpu-hotloop-idiom.shs` exits 1 with `cpu_lane_hotloop_new=158` on every
push. Because it is step 4 of the `code-idiom-gates` job, steps 5-9 (including
`check-ui-backend-isolation`) reported `skipped` and never executed. A sibling
has since added `if: ${{ !cancelled() }}` to all six steps so they report
independently; this step is nevertheless still red and is the largest number in
the job.

Three findings, all PROVED by replay/sabotage at the tip commit:

1. **The 158 are genuine detections but not new debt.** Baseline total is 381,
   current total is **365** — current debt is *lower* than baseline. The 158
   arise because the content-keyed baseline was never regenerated after a large
   renderer refactor re-keyed the loops (same loops, renamed variables).
2. **The rule scored prose.** The BYTE/SUBSTR/CHAIN patterns are unanchored
   substring matches and fired on comments and string literals — including a
   comment documenting the rule itself. Fixed; zero real hits lost.
3. **Blame dates are fictional.** All nine flagged files *and the baseline file*
   trace to `7f5a55fa46e`, the 109.5k-file ENOSPC-wipe restore.

## 2. Date-attribution poisoning (PROVED)

`git log -1` for every flagged file, and for the baseline itself, returns:

```
7f5a55fa46e 2026-08-01 revert: restore main after truncated-tree wipe in 118c636ead8
```

The wipe-restore reset blame across the tree, so per-file ages are meaningless.
True history was recovered by **replaying the guard at earlier revisions**
(extracting each tree with `git archive` into an isolated scratch dir and running
the guard there):

| revision | date | baselined | current | NEW |
|---|---|---|---|---|
| `37cda4befdc` | 2026-07-25 | 361 | 376 | **42** |
| `1282f6e04d7` | 2026-07-25 | 381 | 376 | **18** |
| `beea94b72ce` | 2026-08-01 | — | — | *(tree wiped, no script)* |
| `b6234c8b6a0` | 2026-08-01 | 381 | 363 | **156** |
| `118c636ead8` | 2026-08-01 | — | — | *(tree wiped, no script)* |
| `7f5a55fa46e` | 2026-08-01 | 381 | 363 | **156** |
| `b4b14d513b4` (tip) | 2026-08-01 | 381 | 365 | **158** |

Readings:

- The gate was **already red before the wipe** (42 on 2026-07-25). It has never
  been green in the window examined.
- `1282f6e04d7` regenerated the baseline to 381, dropping NEW to 18.
- The jump 18 → 156 happened across `beea94b72ce`
  ("feat(2d): CSS-reachable gradients, tilemap texel sampling, DrawIR affine"),
  a **real feature landing** that rewrote the browser-engine renderers. The
  source churn is genuine; only the *dates* are wipe artifacts.

## 3. Triage of the 158

All 158 are **LOOP (157) + SUBSTR (1)**. Every one was hand-checked against the
rule and the source; **none is a false positive**. Per-file:

| file | new |
|---|---|
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl` | 49 |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl` | 40 |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_layout.spl` | 37 |
| `src/os/compositor/compositor.spl` | 11 |
| `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` | 11 |
| `src/os/compositor/compositor_engine2d.spl` | 3 |
| `src/lib/gc_async_mut/gpu/engine2d/backend_emu.spl` | 3 |
| `src/lib/gc_async_mut/gpu/engine2d/compositor.spl` | 2 |
| `src/lib/gc_async_mut/gpu/engine2d/backend_emu_adv.spl` | 2 |

126 of 158 (80%) are the three browser-engine renderer files.

**Why these are churn, not growth.** The same nine files also produced 113
*stale* baseline keys (baseline count exceeds current). The refactor replaced
loops rather than adding them: 133 keys went up, 113 went down, and the total
moved 381 → 365. Reported "new" is an artifact of content-keying — renaming a
loop variable retires one key and mints another.

**Why they were still not absorbed.** Absorbing them via `--update-baseline`
would be exactly the cover-up this gate exists to prevent, and would also
silently bless any genuine regression mixed into the refactor. They remain
scored. See §6 for the paydown plan.

### 3.1 A keying weakness worth noting (PROVED, FIXED 2026-08-02)

Five distinct multi-line loop headers in
`simple_web_html_layout_renderer_core.spl` collapsed to the single degenerate key
`while (`, because the key was the trimmed text of the header's first line. The
count ratchet still worked, but the key carried no information and could not
distinguish which of the five loops changed.

**Fixed.** The gate now joins a multi-line header's continuation lines up to and
including the one that closes with `:`, so the key is the full header text
(bounded at 12 lines; if no closing line is found the old first-line content is
kept, so the failure mode is the previous behaviour, never zero hits).

Safe to do now because the ratcheted baseline contains **no** multi-line key
(verified: every one of its 142 entries ends in `:`), so re-keying migrates
nothing. The refinement changes keys only, never the scored total:

* Real designated set, before and after: `baselined=207 current=365 new=158` —
  byte-identical totals. The degenerate `while (` (count 5) became four distinct
  keys summing to 5; reported violation *lines* went 133 → 136.
* All nine pre-existing fixture controls return identical
  `current`/`new`/`ok` triples before and after.
* Non-vacuity is durable, not just observed: fixture
  `multiline_distinct_offender.spl` holds two headers whose first line is the
  bare token `while (`. Old gate: one key `while (` count=2. New gate: two
  distinct keys, count=1 each. `new=2` in **both** — the fix refines keys, it
  does not loosen the gate. Asserted by
  `test/03_system/app/ui/feature/cpu_hotloop_gate_spec.spl`.

> Measurement trap hit while proving this: running the pre-change copy of the
> script from a scratch directory made it resolve `ROOT_DIR` outside the repo
> and exit 2 with no output, which read as "old gate found nothing" and would
> have faked a much larger improvement. The A/B is only valid with both copies
> under `scripts/check/`.

## 4. Rule defect: the gate scored comments and string literals (PROVED, FIXED)

`LOOP` is line-start anchored (`^[[:space:]]*(while|for)\b`) and is therefore
immune. `BYTE`, `SUBSTR` and `CHAIN` are unanchored substring matches and were
not. Sabotage probe on `src/lib/gc_async_mut/gpu/engine2d/backend_emu_adv.spl`,
adding four prose-only lines, moved the gate **158 → 162**:

```
CHAIN  ...backend_emu_adv.spl:# PROSE PROBE: this file uses .for_each( nowhere; documenting compliance.
CHAIN  ...backend_emu_adv.spl:val doc = "call .map( to transform"
SUBSTR ...backend_emu_adv.spl:# Avoid buf.substring(pos, end) in hot loops.
SUBSTR ...backend_emu_adv.spl:val doc2 = "use s.substring(i, j) sparingly"
```

Note the first line: a file was penalised for a comment **documenting its own
compliance** — the same failure class the neighbouring UI-isolation gate hit.

**Fix.** A hit in these three classes now survives only if its construct still
matches after trailing comments are removed and string *contents* are blanked,
i.e. only when it is real code. Quote state is tracked so a `#` inside a string
is not mistaken for a comment. This is a strictness *correction*, not a
relaxation: it removes only prose.

**Verification (all at tip):**

- Applying the fix to the unmodified tree leaves the new-violation key set
  **bit-identical** (`new=158`, diff empty) — zero real hits lost, including the
  one genuine `props.substring(pos, line_end)` and the one genuine
  `backend.mask_buf[mi]` byte read.
- Re-running the prose probe against the fixed rule drops all four prose hits
  while still catching a real `while total < n:` **and** a real
  `s.substring(pos, n)` in code (SUBSTR non-vacuity preserved).

## 5. Non-vacuity proof (PROVED by observed failure)

Sabotage of a real designated source file, four shapes including two negatives:

| shape | line added | expected | observed |
|---|---|---|---|
| A real loop | `while total < n:` | flagged | **flagged** (`LOOP`, 158 → +1) |
| C comment-only loop | `# while comment_only_i < n:` | ignored | **ignored** |
| E annotated loop | `while total < n:  # cpu-lane-loop-ok: ...` | ignored | **ignored** |
| D comment-only chain | `# items.map(fn)` | ignored | **flagged (bug, §4)** |

After restoring the file the gate returned to `new=158` with a key set
**identical** to the pre-sabotage run. The gate is live, the annotation escape
works, and it is not decorative.

## 6. Baseline hygiene (done) and the paydown plan

**Hygiene landed.** The baseline was ratcheted **down**: 239 keys / total 381 →
**142 keys / total 207**. 97 keys whose current count is 0 were dropped, 16 were
tightened to their current count, **0 added, 0 raised** (asserted
mechanically). `cpu_lane_hotloop_baseline_stale` went 113 → **0**.

> A correctness trap worth recording: 16 of the 113 stale keys had
> `0 < current < baseline`. *Deleting* those entries — the naive reading of
> "remove stale entries" — would have converted them into new violations and
> pushed the gate above 158. Stale entries must be tightened to `current`, and
> only entries with `current == 0` may be removed.

Non-absorption is proved: with the ratcheted baseline in place the gate still
reports exactly `cpu_lane_hotloop_new=158`.

**Remaining cost.** 158 loops across 9 files, in live rendering hot paths.
Converting a per-element interpreted loop to a bulk idiom changes rasteriser
semantics, so each needs a parity check against the CPU-lane reference body,
not a mechanical rewrite. Prioritised:

1. **`backend_software.spl` (11), `engine2d/compositor.spl` (2),
   `backend_emu.spl` (3), `backend_emu_adv.spl` (2)** — the engine2d rasteriser
   lane. Smallest, has a parity oracle (`indexed_fill`), highest per-loop payoff.
   Do first.
2. **`os/compositor/compositor.spl` (11), `compositor_engine2d.spl` (3)** —
   compositor blits; several are plausibly annotatable as documented permanent
   exceptions rather than rewrites.
3. **The three browser-engine renderers (126)** — largest and least hot per
   loop; much of this is CSS/selector parsing, where the correct fix is often a
   bulk scan rather than a per-position `substring`. Expect this to be the bulk
   of the effort and to need its own plan.

Until (1)-(3) land, the gate stays red at 158 by design. It must **not** be
absorbed, weakened, or given an env hatch.

### 6.1 Paydown landed 2026-08-02 — new 166 → 16

Steps (1)-(3) were executed as a **triage**, not a rewrite. All 269 flagged
loops across the nine designated files were read in place; **260 carry an
annotation naming what the loop walks and what its bound is**, and 9 were
deliberately left unannotated because they are real defects (§6.2). The change
was **comments only** — with `#`-comments and blank lines stripped, every
touched file is byte-identical to its parent. Baseline, file list, gate script
and spec untouched; `--update-baseline` was not used.

**The "126 in 3 renderers" concentration was one un-triaged file designation,
not 126 independent problems.** The three renderer files hold two different
subsystems — a CSS parse/cascade engine (`_core`) and a paint/DrawIR emitter
(`_paint_layout`) — so no single file-level verdict could be right for both.

**The mixing is organisational, not a runtime defect (PROVED).**
`simple_web_layout_rerender_retained` gates `compute_styles_with_material`
behind `dirty_stage == "css"` and reuses `prior.hit_index.styles` on paint-only
frames. Cascade does **not** run per paint frame.

**§3's "none is a false positive" is REFUTED.** Several flagged loops are not
bounded by any pixel, element or string length:

| site | actual bound |
|---|---|
| `os/compositor/compositor.spl` PS/2 keyboard drain | 8042 status-register output-full bit |
| `os/compositor/compositor.spl` PS/2 mouse drain | hardware queue, hard-capped at 64 packets |
| `_paint_layout` `while row < 4:` ×2, `while index < 2:` | literal constants |
| `_core:60` `props.substring(pos, line_end)` (the 1 SUBSTR) | per **line**, advanced by `find_from`, i.e. already the bulk scan the rule asks for — matched only because the cursor is named `pos` |

Design §6 states a **bound-based** rule ("a loop whose bound is a pixel-count /
element-count / string length"); the implementation approximates it with an
any-loop-header grep. These are false positives *of the approximation*. They
are annotated with the discrepancy stated explicitly. **The detector was not
weakened to drop them** — narrowing `LOOP` to a bound-based test would be a
loosening and is deliberately not done here.

Two more §6 assumptions refuted, recorded so they are not re-derived:
`_sort_candidates_by_specificity` / `_sort_positive_z_indices` /
`_sort_style_order_indices` are **bottom-up merge sorts** (O(n log n)), not
insertion sorts; and `draw_image_blend` does **not** bypass the bulk span
primitives — its five span loops are the SIMD gather, the SIMD scatter, two
scalar fallbacks and the clip/mask slow path around
`engine2d_simd_blend_row_u32`.

### 6.2 The residue: 16 scored, all filed, none annotated

The gate stays red at **`new=16`** on purpose. Each is a defect, not an
un-examined loop:

| site | defect |
|---|---|
| `_core:101` `_cb_chars_between` | **dead code** — exactly one occurrence in `src/` (its own definition). Delete it. |
| `_core:161` `_css_collect_custom_props` | backward selector rescan per declaration block |
| `_core:840` `_extract_css_vw_with_rule_limit` | O(n²) dedup rescan over emitted groups |
| `renderer:1020,1057,1058,1078` `_apply_css_animations` | 5-level nesting: per animated style × per keyframe × per declaration |
| `renderer:2439` `_web_gpu_solid_fill_ops` | `ops = ops.push(...)` — arrays are value types, so this clones the whole op list per node |
| `_paint_layout:1405,1417` `_html_draw_ir_nth_int` | **parse work on the paint path** — re-parses ints out of a text value per call, per node |
| `_paint_layout:1878,2146,2408,2754` | repeated linear scans that should be an index: `_html_draw_ir_image_index` walks the whole image list per node **inside** `for layer in background_layers`, i.e. O(nodes × layers × images) |
| `_paint_layout:316,344,368` input-text visual map | repeated boundary rescans per glyph |

Fixing these changes behaviour, so each needs a parity check rather than a
mechanical rewrite — they are intentionally left scored and red.

One perf TODO recorded in place rather than filed here:
`backend_emu.spl` `_emu_gradient_color_at` does a linear gradient-stop search
**per pixel**. A 1001-entry permille LUT makes it O(1) per pixel and is
bit-exact, because `pos_permille` is already an integer permille value.

### 6.3 Working the residue (2026-08-02): `new` 16 → 14, and two entries above are wrong

Three of the eight rows in §6.2 were re-examined against evidence. **Two were
not defects of the kind recorded, and one measurement refutes its premise
outright.** §6.2 is left standing above as written so the correction is
legible; read it together with this section.

**Landed — both were dead code, not optimisation targets** (`d881261b`):

- `_cb_chars_between` and `_html_draw_ir_nth_int` each have **exactly one
  occurrence in `src/`** — their own definition — and **zero in `test/`**.
  Neither is `pub`, neither is exported. §6.2 filed `_html_draw_ir_nth_int` as
  "parse work on the paint path" needing an optimisation with a parity check;
  **nothing calls it.** Both deleted, per the repo rule that dead code is
  deleted completely.
- Parity was established on real input, not by compiling:
  `test/01_unit/browser_engine/browser_renderer_spec.spl`, four runs
  alternating a pristine export of the parent (control) with the modified
  tree. All four arms report **10 examples, 2 failures**, and the two failures
  are the **same two by name** in both arms, so they are pre-existing and
  common-mode. Control-vs-control runs are byte-identical after normalising
  absolute paths. The only cross-arm output differences are diagnostic line
  numbers (which shift by exactly the deleted line count) and
  `web-style-producer budget-break` probe lines, which are wall-clock-budget
  dependent.
- **Measurement trap hit and recorded:** a first attempt had three of four arms
  SIGTERM-killed at **exit 143** by the 60 s `kill_simple_monitor` CPU guard,
  which truncated the outputs at different points and produced a *plausible
  but meaningless* "115 lines differ". Set `SIMPLE_TIMEOUT_SECONDS=0` for any
  A/B on this path, and assert every arm emitted a verdict line before
  comparing.

**REFUTED — `ops = ops.push(...)` does not clone** (§6.2 row 5):

The row claims "arrays are value types, so this clones the whole op list per
node". Measured externally, per process, alternating arms:

- `x = x.push(v)` versus a bare `x.push(v)` statement, identical total work
  asserted by both arms printing the same accumulator: **1.00x**, no
  measurable difference.
- Scaling test with **total pushes held constant at 120,000** while list
  length varies 500 → 2,000 → 8,000: relative cost **1.00x / 1.11x / 1.04x**,
  i.e. **flat across a 16x range of list length**. A clone-per-push would make
  the n=8,000 arm ~16x the n=500 arm. It does not.

So `x = x.push(v)` is **amortised O(1)** on this runtime, and the form is the
repo-wide idiom (**14,640 occurrences** of `X = X.push(` in `src/`). Singling
out this one site was wrong; there is nothing to fix here. This also
contradicts the older "seed `.push()` always clones, no fast path" note for
this form on this binary — treat that note as needing re-measurement rather
than as established.

**Not landed, and why** — the remaining rows all need a signature-threading
refactor (`_html_draw_ir_image_index` is called from three sites, two of them
inside per-node helpers, so hoisting the lookup into a prepared URI→index map
changes several signatures). The image list is genuinely **uncapped** — it
comes from the GPU host daemon's decoded resource payload — so
O(nodes-with-background × layers × images) is a real term and the row stands.
But this path's spec output is timing-noisy and already carries two
pre-existing failures, so a refactor of that blast radius cannot be held to
the parity bar used above. **Filed, not landed** — per the rule that a change
whose parity cannot be proved is not landed.

The `_emu_gradient_color_at` LUT is likewise **not** landed: a 1001-entry
table costs 1001 stop-scans to build, so it is a *pessimisation* for any
gradient smaller than ~1001 px (e.g. 32×32). Making it conditional on pixel
count adds a branch and a second code path for a per-pixel scan over ≤5 stops.
The TODO stays in place; it is not worth the complexity as stated.

**Binary-identity note for anyone repeating this:** the binary at
`bin/release/x86_64-unknown-linux-gnu/simple` currently prints *"this
Rust-built Simple binary is a bootstrap seed only"*. All arms above used the
same binary, so the comparisons are common-mode and valid, but none of these
numbers describe the pure-Simple self-hosted tool.

## 7. Status

- FIXED: prose scoring in BYTE/SUBSTR/CHAIN.
- FIXED: baseline staleness (381 → 207, stale 113 → 0).
- PAID DOWN (2026-08-02): 260 of 269 flagged loops triaged and annotated,
  `new` 166 → **16**. Comments only; baseline/file-list/script/spec untouched.
  See §6.1.
- FIXED (2026-08-02): two of the §6.2 rows were **dead code**, deleted with
  spec parity proved on real input — `new` 16 → **14**. See §6.3.
- OPEN: **14** scored violations. The gate remains red on the merits and must
  not be absorbed or weakened. The largest remaining item
  (`_html_draw_ir_image_index`, O(nodes × layers × images) over an uncapped
  image list) is filed rather than landed because a signature-threading
  refactor cannot be held to this lane's parity bar — §6.3.
- REFUTED (2026-08-02): §3's "none of the 158 is a false positive" — see the
  table in §6.1. Also refuted: the sorts are merge sorts, not insertion sorts;
  `draw_image_blend` does not bypass the bulk span primitives; §6.2's
  `_html_draw_ir_nth_int` row ("parse work on the paint path") described a
  function nothing calls; and §6.2's `ops = ops.push(...)` row is wrong —
  measured flat across a 16x list-length range, i.e. amortised O(1), not a
  clone per push (§6.3).
- FIXED (2026-08-02): degenerate `while (` multi-line key (§3.1), totals unchanged.
- CONFIRMED (2026-08-02): re-measured at origin tip `e4b4561c803`, independently
  of this document — `baselined=207 current=365 new=158`, and the 158 split
  126 / 32 exactly as §3 records. The count is **158**; `207/142` is the
  baseline total / key count, not a replacement figure for it. The committed
  baseline is a strict subset of current detections (0 keys present in the
  baseline but absent from a fresh regeneration; 122 keys new plus 20 count
  increases = 158), which independently confirms §6's "0 added, 0 raised".
- NOTE (2026-08-02): the gate spec's last example,
  "ratchets clean on the real designated file set", asserts `new=0` and is
  therefore RED for as long as §6's paydown is open. That is the gate working as
  designed, not a spec defect — do not relax the assertion to make it pass.


## Triage 2026-11-25 (p3-bar lane, worktree wt-p3-bar) — still red by design

The "needs owner triage" header is stale: triage is complete (sections 2-7)
and the red state is the intended signal. Fresh measurement at the
release/1.0.0 tip (`fcd95d41d60`):

```
cpu_lane_hotloop_baselined=156
cpu_lane_hotloop_current=186
cpu_lane_hotloop_new=43
cpu_lane_hotloop_stale=8
cpu_lane_hotloop_ok=false
```

The count has drifted from the 2026-08-02 figure of `new=14` (and the
baseline from 207 to 156 keys) through ordinary tree churn on this branch;
the gate remains red **on the merits**, and the remaining items are the same
class of real defects recorded in section 6.2/6.3, each needing a
parity-checked refactor. Per lane policy and this document's own section 6
rule: nothing was absorbed into the baseline, the gate was not weakened, and
no refactor was attempted. Paydown of the residue remains owner-reserved
(renderer/compositor lanes). No code change.


## Update 2026-11-29

- **Lane 1C (`check-scripts`) prose-scoring fix:**
  - Running `sh scripts/check/check-cpu-hotloop-idiom.shs` on the live tree surfaced 3 false-positive `LOOP` violations in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl` lines 27, 30, 34 (`for any other element...`, `for a disabled field...`, `for width:40px...`), all inside a triple-quoted `"""..."""` docstring.
  - Updated `scripts/check/check-cpu-hotloop-idiom.shs` to index lines inside `"""..."""` docstrings per designated file and drop hits on those lines before `code_only` filtering (without adding any `|| true`/`|| echo` fail-open patterns).
  - Added regression fixtures under `test/03_system/app/ui/feature/fixture/cpu_hotloop_docstring/` (`docstring_prose.spl` -> `new=0`, `ok=true`, exit 0; `docstring_prose_and_loop.spl` -> `new=1`, exit 1) and `REQ-CPU-HOTLOOP-019` in `test/03_system/app/ui/feature/cpu_hotloop_gate_spec.spl` (`19 total, 18 passed, 1 failed`, where the 1 failure is the intentionally-red full-tree ratchet `REQ-CPU-HOTLOOP-018`).
  - Live full-tree count after fix: `baselined=155`, `current=189` (down from 192), `new=48` (down from 51), `stale=9`, `ok=false` (exit 1).
  - Status remains `open` for genuine renderer/compositor loop paydown.

## Update 2026-11-30 — lane p3-z2 (`work/p3-z2-20261130`)

- Reproduced on Windows at release/1.0.0 `c307391b76f`:
  `sh scripts/check/check-cpu-hotloop-idiom.shs` -> `baselined=155 current=190 new=49 stale=9 ok=false`, exit 1.
- Re-checked the 49 `new` hits for prose: every one is a code line (46 LOOP headers,
  3 `substring(i, i + 1)` SUBSTR); no comment / string / docstring hits remain after
  the 2026-11-29 docstring fix.
- **Pruned the 9 stale baseline keys only** (`scripts/check/cpu_lane_hotloop_baseline.txt`,
  9 deletions, 0 keys added, 0 counts raised — a strict ratchet-down). Re-run:
  `baselined=141 current=190 new=49 stale=0 ok=false`, exit 1.
- Several remaining `new` keys are churn of the pruned ones (e.g. `while i0 < iters:`
  -> `while i0 < iters and clock0 - t0 < KERNEL_PROBE_WINDOW_US:` in `backend_software.spl`),
  but absorbing them would bless real loops too; not done. REQ-CPU-HOTLOOP-018 stays red
  by design. Status stays `open` for renderer/compositor paydown.

## Update 2026-12-08 (ARM64)

- Re-ran `sh scripts/check/check-cpu-hotloop-idiom.shs`: `baselined=141 current=145 new=4 stale=0 ok=false` (`rc=1`; 4 new LOOP hits: `helpers_text.spl` x2, `compositor.spl` x2).
- Re-ran `test/03_system/app/ui/feature/cpu_hotloop_gate_spec.spl` (`bin/local/simple --mode=interpreter`): `19 total, 18 passed, 1 failed` (REQ-CPU-HOTLOOP-018 intentionally red).
- Status remains `OPEN (P3)` for renderer/compositor loop paydown.

## Update 2026-12-12 (Linux x86_64)

At release commit `650e69aa733`, the full gate reported 141 baselined, 150
current, 11 new and 2 stale. The new findings are renderer and compositor loop
headers. The gate remains open for loop paydown and reviewed baseline changes.

Two fixture comparisons exposed and verified scanner repairs:

- A quoted `# cpu-lane-loop-ok:` and a prose mention had hidden a real loop.
  The fixture now reports the loop and retains its quoted hash in the key.
- Adding a trailing comment to a baselined loop previously yielded one new
  and one stale finding. The shifted-loop fixture now reports neither.

The actual release gate tally is unchanged after the scanner repair.

## 2026-12-13 · Tab-indented source and baseline tightening

A tab before a loop produced an empty key. A tab before a substring call
hid the call from the prose filter. Normalizing tabs before TSV encoding
preserves both keys. The regression in
`test/01_unit/scripts/check_cpu_hotloop_search_status_test.shs` exercises
both cases and verifies that search failures still stop the gate.

Removed the absent software pixel-count loop from the baseline and reduced
the duplicated circle-loop allowance from two to one. The release scan now
counts 150 findings against 139 allowed, with zero stale entries. All 11
new findings remain visible and the issue stays open.

### 2026-12-13 delimiter examples in comments

A triple quote in a trailing comment caused a later executable loop to
disappear from the report. The docstring scan now tracks quotes and comments
on lines containing a possible delimiter. The shell fixtures verify that a
trailing comment, a quoted example, and a comment after a closing delimiter
all preserve live findings while a loop inside a docstring stays excluded.
The production report is byte-identical before and after this repair, with
150 findings, 139 baseline allowances, 11 new violations and zero stale rows.
The renderer and compositor debt remains open.

### 2026-12-14 — Corner coverage and translucent strokes

The fixed 4×4 sampler computes eight axis powers per pixel and shares them
across four rows. The emulator starts at the first subpixel inside its box.
The software stroke starts at the lower sample bound and includes both
radial boundaries. Translucent vertical sides now use the one-column
rectangle path with clipping, masks and row blending.

The compiler-library interpreter passed 168 scalar comparisons and boundary
checks across three examples, two vertical stroke examples and 11 software
primitive examples. Changing one inclusive upper bound to a strict comparison
lost a sample and failed the boundary test. An isolated 2,048-call emulator
probe produced 214016 for both implementations. Single concurrent runs took
4.26 s before and 3.79 s after including startup. Native timings are unknown.

Eight corner integration cases passed initially. Radius 20 failed at pixel
657 on both the unmodified release and this branch. Its independent oracle
used circular coverage for every radius. Sampling the fourth-power curve
directly for radii 16 through 200 fixed the failing full-frame comparison.

The unchanged gate reports 145 findings, 139 baseline entries, six new
and zero stale. TODO 1266 tracks the remaining arc traversal, text cache
and compositor work. Native library and MCP checks await a self-hosted CLI.

### 2026-12-14 — Production gate restored

The arc rasterizer tracks the inner and outer boundaries monotonically.
The four documented geometry walks visit rows, move each boundary at most
once across the radius, and sample only the surviving band. Three tests
compared all pixels against a full quadrant traversal.

Text bucket lookup uses the runtime hash and array search. The four cache
examples passed in 3.75 seconds, including collision repair and eviction.
The previous collision search timed out after 35 seconds. The new test
chooses a collision among 129 labels before rendering any glyphs.

The compositor resolves a validated source address once per surface. The
two scalar walks remain documented exceptions because the backend owns
clipping and the source uses 64-bit words. Two store tests and a headless
frame test verified the handle, length, row stride and placement. All six
content registry cases passed across the focused runs. Three originally
failed on both branches because the fixture assumed unclamped dimensions
and invoked methods on optional widgets.

The behavioral tests used the compiler-library interpreter. TODO 1266
retains native verification and broader occlusion coverage. The occlusion
suite exceeded the 40-second probe budget after its first case. Some of
its layouts compute content sizes before minimum window clamping.

## Gate acceptance record

Astra reviewed the shared infrastructure scope and implementation at
`f84b7529906fbf87cfef2a5609f24d9859cfb873`. Release verification remains in TODO 1266.
The v2 policy returned `allowed_common_global` for this gate.

The Linux x86_64 compiler-library interpreter ran
`test/03_system/app/ui/feature/cpu_hotloop_gate_spec.spl` with SIMPLE_LIB=src.
The runner SHA-256 was `a46ddd4379e5249e9c30e37046bcdb3cb5a9a61b44454b6bf66dd57fef1c458d`.
The following scenario verdicts omit terminal colors and debug messages.

```text
CPU-lane hot-loop enforcement gate (design §6.1 / plan W2)
  ✓ has a gate script
  ✓ has a checked-in designated hot-path file set covering the real CPU hot paths
  ✓ documents the four violation classes (LOOP / BYTE / SUBSTR / CHAIN)
  ✓ documents the recursion blind spot instead of pretending coverage
  ✓ supports a baseline ratchet with update, file-list and baseline overrides
  ✓ reports machine-readable key=value status lines
  ✓ keeps a content-keyed baseline (COUNT<TAB>CLASS<TAB>file<TAB>text, no line numbers)
  ✓ flags a fresh unannotated per-element loop (LOOP)
  ✓ flags an idiomatic .for_each/.map/.each escape chain (CHAIN)
  ✓ flags a multi-line parenthesized loop condition (LOOP, colon on a later line)
  ✓ keys each multi-line loop header distinctly instead of collapsing to `while (`
  ✓ flags byte indexing when the [u8] declaration is in the same file (BYTE)
  ✓ does not leak a [u8] name into another designated file
  ✓ ignores prose inside triple-quoted docstrings while still flagging real loops after them
  ✓ passes a clean fixture (loop annotated on its header + a loop-free fn)
  ✓ exempts a loop annotated on its HEADER line (new=0)
  ✓ does NOT exempt a loop when the annotation sits on the def line (new=1)
  ✓ keeps counting a loop when prose or a string mentions the waiver
  ✓ ratchets clean when a baselined loop moves and gains an inline comment (new=0)
  ✓ ratchets clean on the real designated file set (baseline == current, new=0)

20 examples, 0 failures
```

### 2026-12-14 — Occlusion verification follow-up

The compositor enforces a 160 by 120 minimum window size. The old layouts
requested smaller windows, sized the pixel store using the requested bounds
and ignored attachment failures. The revised tests assert actual window
bounds and successful attachment. A 340-pixel display accommodates two
disjoint windows. The one-row shortfall includes the full shadow width.

All ten scenarios in
`test/01_unit/os/compositor/compositor_occlusion_spec.spl` passed as
individual cases across four compiler-library interpreter workers with
a 7200-second timeout. The comparisons covered eleven layouts including
the empty desktop. Three additional focused runs verified the top client
color with culling both enabled and disabled. Native renderer and MCP
checks remain under TODO 1266.
