# GUI Design Mockups — Simple Developer Server (SWA Glass Theme)

**Theme Baseline:** SimpleOS-derived glass surfaces (`fluid_light` / `aetheric_dark`), readable opaque code panels, `>= 4.5:1` contrast, keyboard-navigable landmarks (`Tab`, `Shift+Tab`, `/`, `g+i`, `g+w`, `g+t`, `g+c`, `g+m`), responsive down to `320px` CSS width.

## 1. Unified DevHub Project & Caret Shell (`/app/devhub`)

```text
+----------------------------------------------------------------------------------+
| [Simple Dev Server]  Realm: acme.lan  Project: core-compiler   [Search / ]  [@alice] |
+------------------+---------------------------------------------------------------+
| Nav (Keyboard)   | Issue #42: Fix SWA route traversal [Open]  Rev: 4             |
| > [1] Overview   | Linked: BUG-109 | FEAT-401 | Wiki: Build@r7 | SSpec: FAILED    |
|   [2] Issues     |---------------------------------------------------------------|
|   [3] Wiki       | Tabs: [Timeline] [Reproducer (files://v3)] [Trace] [Chat]      |
|   [4] Caret Trace|  > Reproducer: trace_repro.log (1,024 B, sha256:9a3f...)      |
|   [5] SCV Queue  |  > Caret Evidence: test_traversal -> FAILED (run #881)        |
|   [6] Files      |  > SCV Topic: refs/topics/core/alice/req-42 -> PUBLISHED      |
|   [7] Chat       |  > Action: [Create Fix Plan] [Open Meeting] [View in CLI]     |
|   [8] Meetings   +---------------------------------------------------------------+
|   [9] Services   | Focus-visible ring: 2px solid #2563EB | Status: ready=true     |
+------------------+---------------------------------------------------------------+
```

## 2. Managed Service Console & Meeting Stage (`/app/service-console`, `/app/meetings`)

- **Service Console:** Lists active generations, 6 component pool depths, queue age, singleton fencing epochs, SCV delivery status (SSE live stream), and 13-owner isolated checkpoint/restore triggers.
- **Meeting Lobby & Stage:** Displays explicit consent badge (`E2EE=off / Consented Recorder=on` or `E2EE=on / Server Recorder=disabled`), 1 active `1 Mb/s` stage tile + 9 `150 kb/s` thumbnails (`2.35 Mb/s` bounded layout), and moderator mute/revoke controls backed by immediate media-node enforcement.
