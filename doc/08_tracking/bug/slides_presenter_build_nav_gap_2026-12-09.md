# Slides presenter: build navigation, reorder, transition easing missing (2026-12-09)

Status: closed — gaps 1-3 closed 2026-12-09 on branch
`work/gap-slides-build-nav-20261209`; gap 4 closed 2026-12-10 on
`work/followup-slide-easing-20261210` (stacked on #15806); two adjacent
defects fixed earlier.
Lane: WP-14 Slides slice, branch `work/wp14-slides-nav-20261209`.

## Closed 2026-12-10 (gap 4: transition easing)

- `TransitionTiming {duration_ms, easing}` + `transition_timing_new` (refuses
  duration < 0, `steps(...)`, control bytes, and anything
  `parse_timing_function` rejects — incl. cubic-bezier x1/x2 outside [0, 1])
  and `transition_progress(kind, timing, t_ms)` in
  `src/app/office/slides/transitions.spl`. The easing math is reused from
  `std.common.animation.timing` (`evaluate_timing` / `cubic_bezier_at`); no
  new solver. Progress is clamped to [0, 1]; `""`/`none` kind or 0 ms is 1 at once.
- `Slide.transition_timing` (default 0 ms linear) carried by every copy helper;
  `set_slide_transition_timing`; `SlidesApp.present_transition_progress(t_ms)`.
- Deck format: `@transition-timing: <ms> <easing>`, written only when not the
  default; old decks load with the default; malformed lines load as default
  and are listed by `deck_transition_problems(content)`.
- `office_api.spl`: `transition_timing` reported dropped on pptx save
  (`pptx_export.spl` `_transition_xml` writes the kind only).
- Spec: `test/01_unit/app/office/slides/slides_transition_easing_spec.spl` —
  0/11 before, 11/11 after on the seed. Repro: "maps_start_mid_and_end_exactly_for_every_named_easing"
  (bc-solved mid oracles); generalization: "generalizes_to_an_off_center_point_of_ease_in_out",
  "solves_a_custom_cubic_bezier_through_the_shared_solver". Sabotage (upper
  clamp disabled) turns "clamps_progress_to_the_unit_interval" red.
- Known limits: pptx import/export of duration/easing absent (`spd`/`p14:dur`
  not written); `steps()` easings refused for slides.
- Review fixes (#15826): a hand-built `TransitionTiming` with a line break in
  its easing injected deck structure on save. `set_slide_transition_timing` now
  refuses an invalid timing (slide unchanged), and `_slide_content_lines` writes
  an invalid easing %-escaped, so on load it is refused and reported
  ("refuses_an_injected_easing_in_the_slide_setter",
  "escapes_an_injected_easing_on_save_and_reports_it_on_load"; writing the raw
  easing turns the latter red). A second valid `@transition-timing:` line on
  one slide is now reported as a duplicate by `deck_transition_problems`
  ("reports_a_second_valid_timing_line_on_one_slide_as_a_duplicate"). 14/14.

## Closed 2026-12-09 (gaps 1-3)

- `Slide.builds: AnimSequence` (default empty, `src/app/office/slides/slide.spl`);
  every copy helper carries it; `set_slide_builds` added.
- Deck format persists builds as `@build: <target> <effect> <category> <trigger> <dur> <delay>`
  lines (`deck_format.spl` `_extract_builds` / `_slide_content_lines`); old decks load with 0 builds.
- `SlidesApp.build_step` + `present_next` / `present_prev` (steps through onClick
  groups, prev from step 0 -> previous slide's last step, clamps at both ends);
  `delete_slide` keeps the shown slide (shifts index) or restarts at step 0 when it
  is the shown slide deleted; `move_slide(from, to)` with range checks, active
  follows its slide.
- `office_api.spl` reports `animation_builds` as dropped on pptx save (no `<p:timing>` writer).
- Spec: `test/01_unit/app/office/slides/slides_build_nav_spec.spl` — 0/11 before,
  11/11 after on the seed; sabotage (prev lands at step 0) turns
  `steps_back_into_the_previous_slides_last_build...` red.
- Review fix: `@build:` text fields are escaped (`%-` empty, `%25 %20 %09 %0A %0D`),
  so newline injection (2 slides -> 3) and space/empty loss are closed; malformed
  `@build:` lines are listed by `deck_build_problems(content)` (deck parsing had
  no diagnostic channel). Also fixed `_rstrip` (`deck_format.spl`), which mixed
  code-point `len()` with byte `slice` and cut the last bytes of every non-ASCII
  deck line on load. Specs: "keeps_a_newline_in_a_build_field_from_injecting_deck_structure",
  "round_trips_spaces_empty_fields_percent_and_non_ascii_exactly",
  "reports_each_malformed_build_line_on_load",
  "keeps_the_last_bytes_of_non_ascii_deck_lines_on_load" (15/15; sabotaging the
  `\n` escape turns the injection spec red).
- Known limits: `parse_deck` reassigns slide ids positionally (`slide1..N`) on
  load; pptx import/export of builds absent; `macro_open_deck` does not yet
  surface `deck_build_problems`.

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
4. **(Closed 2026-12-10, see above.) Transitions have no easing.** `src/app/office/slides/transitions.spl:10`
   `SlideTiming` carries transition name, duration and advance only.
   Unblock: add a `TimingFunction` (reuse `std.common.animation.timing`, do not
   reimplement bezier) and evaluate progress with `evaluate_timing`.
