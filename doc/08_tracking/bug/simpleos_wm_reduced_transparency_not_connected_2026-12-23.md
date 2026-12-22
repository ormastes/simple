# SimpleOS window manager: reduced transparency has no effect

- Status: OPEN
- Found: 2026-12-23
- Area: `_wm_root_behavior_attrs` in
  `src/os/compositor/simple_web_window_renderer.spl`

The function always writes the standard transparency mode, and no SimpleOS
setting reaches it. The themes have rules for reduced transparency, but on
SimpleOS nothing can turn them on. Window content with reduced transparency is
therefore untested there.

Wanted: a setting that reaches the attribute, and a spec that checks the window
content of every theme in both modes.
