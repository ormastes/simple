# CSO-03: Mouse-First TUI Geometry, Modal Dialogs & Carbon Badges

Unit specification covering `REQ-CSO-03` (`mouse_router`, `host_picker`, and `session_launcher`).

## Scenarios Verified

1. **SGR 1006 Enable/Disable & Byte Decoding**: Verifies `MOUSE_ENABLE_SEQ_V1` / `MOUSE_DISABLE_SEQ_V1`, `split_mouse_prefix_len_v1`, and `decode_sgr_mouse_bytes_v1` for press, release, modifier bits, right-drag, wheel up/down, 1-based to 0-based coordinate translation, and rejection of malformed/incomplete sequences.
2. **Topmost Modal Isolation & Zero Click Leakage**: Verifies stacked dialog layers (`host_details` over `host_picker`), local consumption (`consumed_locally == true`, `action == NoOp`, `forward_seq == ""`) for clicks outside modal bounds, press/release control matching, layout revision invalidation, and disabled control rejection.
3. **Double-Click Maximize, Gated Pane Forwarding & Composer Unfocus**: Verifies 400 ms double-click maximize (`ToggleMaximize`), single-click `FocusTerminalPane` with pane-relative SGR forwarding gated on `child_wants_mouse && viewer_holds_control`, `FocusComposer` click unfocus, and wheel scroll routing.
4. **Multi-Size Unicode/CJK Geometry & Carbon Badges**: Verifies exact cell widths across `80×24`, `120×40`, and `160×48`, narrow `80×24` destination/role/connection invariants, grouped host/session rendering, Korean/CJK width clipping under modal overlays, and 24-bit TrueColor 2-char badge sequences (`Lc`, `Wk`, `Cx`, `Cl`, `Gm`, `Oc`, `!!`).
