# cs roster row click does not select the agent (2026-12-16)

Found in the tmux live check (lane T1). With mouse tracking on, an SGR left click
(`ESC[<0;10;3M` + `m`) on roster row 3 (`*1 a1  claude`, with three agents running and a3 selected)
leaves the selection unchanged; the same click inside the agent pane focuses the terminal (`focus: terminal id5`).
`route_mouse_event_v1` (src/app/llm_caret/workbench/mouse_router.spl) handles only
wheel scroll for the roster rect; Press/Release have no roster branch.

Expected: clicking a roster row selects that agent (like Ctrl+G n/p).
Reproduce: launch three stub agents in `cs`, click a non-selected roster row (a1 is screen row 3, a2 row 4).
Status: SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/bd32f039717964d23797ce918820b839009c6973/doc/08_tracking/bug/db/cs_roster_row_click_does_not_select_agent_2026-12-16.sdn)
