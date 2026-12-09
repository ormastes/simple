# Slides presenter: build navigation, reorder, transition easing missing (2026-12-09)

Status: open (feature gaps) — two adjacent defects fixed in the same change.
Lane: WP-14 Slides slice, branch `work/wp14-slides-nav-20261209`.

## Fixed in this change

| Defect | Where | Repro spec | Generalization spec |
|---|---|---|---|
| `add_slide` named new slides `slide_{count}`; after a delete it reused a live id (slide_0, add, add, delete 1, add -> two `slide_2`) | `src/app/office/slides/slides_app.spl` `add_slide` (now `_unused_slide_id`) | `slides_nav_contract_spec.spl` "never_reuses_an_existing_slide_id_after_a_delete" | "keeps_notes_with_their_slide_after_deleting_an_earlier_slide" (identity/notes survive deletes) |
| `delete_slide(-1)` / `delete_slide(count)` deleted nothing but moved `active_slide` (to -1 / last) and set `modified` | `slides_app.spl` `delete_slide` range check | "ignores_a_negative_delete_index_without_changing_state" | "ignores_a_delete_index_past_the_end_without_changing_state" |

Spec: `test/01_unit/app/office/slides/slides_nav_contract_spec.spl` (7/7 green on the seed;
3 red before the fix; sabotaging the range check alone turns 2 red).

Also probed green (no change needed): CSS easing `ease-in-out` at 0/0.5/1 and
`ease(0.5) = 0.802403387584857` (`src/lib/common/animation/timing.spl`
`evaluate_timing`), and `anim_sequence.spl` click count / withPrevious /
afterPrevious / onClick start times.

## Open gaps (no API exists, so no spec can be written against them yet)

1. **No presenter cursor through builds.** `SlidesApp`
   (`src/app/office/slides/slides_app.spl:18`) has only `navigate_slide(index)`;
   there is no `next()` / `prev()` that steps through a slide's onClick build
   groups before advancing to the next slide.
   Unblock: a presenter state `(slide_index, click_index)` with `next`/`prev`
   that uses `sequence_click_count` of the current slide's sequence.
2. **AnimSequence not attached to slides.** `Slide`
   (`src/app/office/slides/slide.spl:37`) has no animation field; the only
   users of `anim_sequence.spl` are its own spec.
   Unblock: add `builds: AnimSequence` to `Slide` (touches every `Slide(...)`
   constructor and the deck format — coordinate with PR #15676, which owns
   `deck_format.spl` / `file_formats.spl` / `office_api.spl`).
3. **No slide reorder.** No `move_slide(from, to)` in `slides_app.spl`.
   Unblock: add it with the same range-check contract as `delete_slide`
   (out of range = no change, not modified) and keep `active_slide` on the
   moved slide.
4. **Transitions have no easing.** `src/app/office/slides/transitions.spl:10`
   `SlideTiming` carries transition name, duration and advance only.
   Unblock: add a `TimingFunction` (reuse `std.common.animation.timing`, do not
   reimplement bezier) and evaluate progress with `evaluate_timing`.
