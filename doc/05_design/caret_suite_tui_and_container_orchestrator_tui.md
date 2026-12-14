# TUI Mockups & Carbon 24-Bit Badge Spec — Caret Suite & Container Orchestrator

**Guides Followed:** [gui_guide.md](../../07_guide/ui/gui_guide.md) · [icon_guide.md](../../07_guide/ui/icon_guide.md)

---

## 1. Three-Panel Workbench (120×40) & Compact Mode (80×24)

### 1.1 Main Workbench (`120×40`)

```text
+----------------------------------------------------------------------------------------------------------------------+
| cs dev-a | [+] New Session  [Host: Local / dev-a v]  [Native v]  [Hosts]  [Grid]                 focus: command 22:30 |
| [Cx Codex] [Cl Claude] [Gm Gemini] [Oc OpenCode]  [Templates]  [Resume]                                              |
+-----------------------------------------+----------------------------------------------------------------------------+
| HOSTS & SESSIONS                        | PANE  worker-b · managed · Codex · Writer (epoch=2, 12ms)                  |
| > Local · dev-a (Linux x86_64)          | $ cat marker.txt                                                           |
|   [Cx] a1  run  [writer]  split         | CARET_STAGE_B_OK                                                           |
| > sim-a · dev-a (shared)                | _                                                                          |
|   [Cl] s1  run  [writer]  container     |                                                                            |
| > worker-b · spark01 (Linux arm64)      |                                                                            |
|   [Cx] b1  run  [writer]  container     |                                                                            |
|                                         |                                                                            |
| DETAIL  b1 (worker-b · managed)         |                                                                            |
|   uid: req-b1  gen: 1  lease: writer    |                                                                            |
|   wt: /tmp/wt/b1  state: Running        |                                                                            |
+-----------------------------------------+----------------------------------------------------------------------------+
| Ctrl+G n/p switch | c new | a hosts | u attn | m term | f focus | r min | Mouse: SGR-1006                            |
| [draft b1#1] > _                                                                                                     |
+----------------------------------------------------------------------------------------------------------------------+
```

### 1.2 Narrow `80×24` Invariant

At `80×24` (`cols < CS_SPLIT_MIN_COLS` or narrow split), the top bar and status header MUST preserve:
- **Destination** (`Target: Local` or `Target: worker-b`)
- **Role** (`Writer` or `Viewer (RO)`)
- **Connection state** (`Connected`, `Reconnecting (2s)`, or `READ-ONLY · link lost 4s ago`)

### 1.3 Host Picker Modal

```text
+------------------------------------------------------------------------------+
| Host picker                                                   [+ Add SSH host] |
|   Target        Hostname   OS / arch       CPU model       CPU    RAM used   |
| > Local         dev-a      Linux x86_64    Ryzen 9950X     12%    21/64 GiB  |
|   sim-a         dev-a      Linux x86_64    Ryzen 9950X     12%    shared     |
|   worker-b      spark01    Linux arm64     GB10            24%    58/128 GiB |
|   win-remote    ws02       Windows x86_64  (unsupported: Linux Podman req)   |
| [Refresh]  [Test connection]  [Details]                     [Cancel] [Select] |
+------------------------------------------------------------------------------+
```

### 1.4 New CLI Sessions Dialog

```text
+------------------------------------------------------------------------------+
| New CLI sessions                                           [Host: worker-b v] |
| Environment [Container v]  Image [Approved CLI image v]              [Check] |
| Project [simple]  Revision [release/1.0.0 @ pinned SHA]       [Sync preview] |
| [x] Codex  [profile v] [model v] [-] 1 [+]  Ready                            |
| [ ] Claude [profile v] [model v] [-] 1 [+]  Login required                   |
| [x] Separate worktrees   [ ] Start in grid         [Cancel] [Start 1 session] |
+------------------------------------------------------------------------------+
```

### 1.5 Add SSH Host 8-Step Wizard

```text
+------------------------------------------------------------------------------+
| Hosts / Add SSH host                                                         |
| Alias [worker-b]    IP or DNS [192.0.2.20]    Port [22]                      |
| SSH user ID [developer]    Login [Interactive password v]                    |
| Roles [x] Worker   [x] CS client   [ ] Controller                            |
| [Verify host]  [Connect]  [Check prerequisites]  [Review installation]       |
| [Enroll]       [Test container]    [Open remote CS]              [Done]      |
+------------------------------------------------------------------------------+
```

---

## 2. Carbon 24-Bit TrueColor 2-Char TUI Badges (`icon_guide.md` §2.1)

| Subject | 2-Char Glyph | Studio Family | Dark Plate Hex (`RGB`) | Glyph Hex (`RGB`) | Contrast |
|---|---|---|---|---|---|
| `Local` host | `Lc` | Obsidian Graphite | `#252C38` | `#F8FAFC` | `>= 11:1` |
| `sim-a` / Worker | `Wk` | Prism Azure | `#154896` | `#FFFFFF` | `>= 8.5:1` |
| `Codex` CLI | `Cx` | Emerald Sage | `#0D5841` | `#FFFFFF` | `>= 8.0:1` |
| `Claude` CLI | `Cl` | Solar Amber | `#6E3B08` | `#FFFDF7` | `>= 8.2:1` |
| `Gemini` CLI | `Gm` | Prism Violet | `#4B2FA6` | `#FAF8FF` | `>= 9.0:1` |
| `OpenCode` CLI | `Oc` | Obsidian Graphite | `#303846` | `#E2E8F0` | `>= 8.4:1` |
| `Degraded / Alert` | `!!` | Crimson Alert | `#7F1D1D` | `#FEF2F2` | `>= 9.2:1` |
