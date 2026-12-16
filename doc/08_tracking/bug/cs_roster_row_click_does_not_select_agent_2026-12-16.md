# cs roster row click does not select the agent (2026-12-16)

Found in the tmux live check (lane T1). With mouse tracking on, an SGR left click
(`ESC[<0;10;3M` + `m`) on a roster row (`2 a2  codex`) leaves the selection unchanged;
the same click inside the agent pane focuses the terminal (`focus: terminal id5`).
`route_mouse_event_v1` (src/app/llm_caret/workbench/mouse_router.spl) handles only
wheel scroll for the roster rect; Press/Release have no roster branch.

Expected: clicking a roster row selects that agent (like Ctrl+G n/p).
Reproduce: launch two stub agents in `cs`, click the non-selected roster row.
Status: open, feature gap in frozen llm_caret; needs a spec plus the
`Allow-Frozen-Legacy-Update: simple-caret-llm-caret` trailer when fixed.
