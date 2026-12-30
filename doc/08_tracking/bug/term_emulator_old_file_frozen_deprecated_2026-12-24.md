# `std.common.term.emulator` is deprecated and frozen beside the new screen

Status: OPEN (removal waits). Decided 2026-12-24.

`src/lib/common/term/` holds two terminal emulators: the new one
(`screen.spl`, `TerminalScreen` over `grid.spl`, fed in place) and the old one
(`emulator.spl`: `TermScreen` with 14 public fields, `TermCell`, `term_new`,
`term_feed`, `term_resize`, `term_cell_at`, `term_render_text`). The old one is
a value API; a wrapper over `TerminalScreen` would have to load and store all
14 fields on every call, which is a second translation layer, and hiding the
fields breaks a public 1.x name. So the old file stays as it is: no repairs,
no features. Line 2 carries the mark (a comment only: see
`deprecation_marks_emit_no_warning_2026-12-24.md`).

It goes when the frozen `src/os` copy goes (phase 2 of the split), or at 2.0.

Its only users on 2026-12-26:

- `src/os/apps/smux/mux_model.spl` (frozen copy)
- `test/01_unit/lib/common/term/term_emulator_backspace_prevention_spec.spl`
- `test/01_unit/lib/common/term/term_emulator_spec.spl`
- `test/01_unit/lib/text/non_ascii_common_scanners_spec.spl`
- `test/01_unit/os/apps/smux/mux_model_spec.spl`
- `test/03_system/tools/smux_named_layouts_spec.spl`

`rules.sdl` row `term_emulator_importers_frozen` fails when another `.spl` in
this repository imports it. It does not see ormastes/simple-os; there
the unused `apps/smux/mux_model.spl` was deleted on the same day.
