# TUI / CLI Design Mockups: Error Report Menus, Workspace Builder & SPM Deploy Menu

Date: 2026-12-08
Design Target: `tui-core` compatible (zero GPU/`Engine2D` dependency; plain ANSI box-drawing + stdin menu fallback).

---

## 1. `npm install` Consent Prompt (Interactive TTY Only; Skips If Org Set or CI)

```text
\x1b[36m┌──────────────────────────────────────────────────────────────────────┐\x1b[0m
\x1b[36m│\x1b[0m \x1b[1m@simple-lang/mcp-server — Optional Remote Error Reporting Setup\x1b[0m      \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m Publisher org: \x1b[33mormastes\x1b[0m   Tool: \x1b[33msimple_mcp_server\x1b[0m                   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m Default privacy mode: \x1b[32mnot\x1b[0m (no network data is ever sent by default). \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m Config file: ~/.config/simple/error_report.sdn                       \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m  [1] \x1b[1mKeep disabled (not)\x1b[0m  — do not report remote errors  [default]   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  [2] \x1b[1mConfigure this tool only\x1b[0m (simple_mcp_server)                    \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  [3] \x1b[1mConfigure org-wide\x1b[0m (applies to all 'ormastes' tools; skips     \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m      re-asking future installs in this org)                          \x1b[36m│\x1b[0m
\x1b[36m└──────────────────────────────────────────────────────────────────────┘\x1b[0m
\x1b[32mSelect [1/2/3] (Enter = 1):\x1b[0m 
```
- When `[2]` or `[3]` is selected: prompts sequentially for `way` (`ask [default] | always | not`), `method` (`gh [default] | http | spool`), `level` (`severe [default] | error | warn | info`), and target `gh_repo` or `https://` `url`.

---

## 2. Interactive Error Report Settings Menu (`simple error-report menu` / `spm config error-report`)

```text
\x1b[36m┌──────────────────────────────────────────────────────────────────────┐\x1b[0m
\x1b[36m│\x1b[0m \x1b[1mSimple Remote Error Report Policy Manager\x1b[0m   (\x1b[33mSDN Config\x1b[0m)              \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m Store: ~/.config/simple/error_report.sdn      DO_NOT_TRACK: \x1b[32moff\x1b[0m      \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────┬─────────┬────────┬────────┬───────────────────┤\x1b[0m
\x1b[36m│\x1b[0m Scope (Org / Tool)   \x1b[36m│\x1b[0m Way     \x1b[36m│\x1b[0m Method \x1b[36m│\x1b[0m Level  \x1b[36m│\x1b[0m Target            \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────┼─────────┼────────┼────────┼───────────────────┤\x1b[0m
\x1b[36m│\x1b[0m org: ormastes        \x1b[36m│\x1b[0m \x1b[32mnot\x1b[0m     \x1b[36m│\x1b[0m gh     \x1b[36m│\x1b[0m severe \x1b[36m│\x1b[0m ormastes/simple   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m   tool: simple_mcp   \x1b[36m│\x1b[0m \x1b[33mask\x1b[0m     \x1b[36m│\x1b[0m gh     \x1b[36m│\x1b[0m error  \x1b[36m│\x1b[0m ormastes/simple   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m   tool: caret        \x1b[36m│\x1b[0m inherit \x1b[36m│\x1b[0m -      \x1b[36m│\x1b[0m -      \x1b[36m│\x1b[0m (org default)     \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────┴─────────┴────────┴────────┴───────────────────┤\x1b[0m
\x1b[36m│\x1b[0m [1] Edit org default (way / method / level / gh_repo / url)          \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [2] Add or override tool policy                                      \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [3] Preview masked GitHub issue draft (dry-run, zero network)        \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [4] Flush pending offline outbox (only where way = ask/always)       \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [5] Reset all policies to 'not'        [q] Save & Quit               \x1b[36m│\x1b[0m
\x1b[36m└──────────────────────────────────────────────────────────────────────┘\x1b[0m
```

---

## 3. App Workspace Creation Wizard (`spm create <name>` / `spm init`)

```text
\x1b[36m┌──────────────────────────────────────────────────────────────────────┐\x1b[0m
\x1b[36m│\x1b[0m \x1b[1mSPM App Workspace Builder\x1b[0m  —  Project: \x1b[33mmy-tui-tool\x1b[0m                   \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m  1. Binary type  : \x1b[32m[cli | tui | gui | service | lib | plugin]\x1b[0m  -> tui\x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  2. Arg mode     : \x1b[32m[no-arg | args | subcommands]\x1b[0m         -> args     \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  3. TUI core     : \x1b[32m[yes (core) | no (heavy/none)]\x1b[0m       -> yes      \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  4. Error report : \x1b[32m[disabled (default) | enabled]\x1b[0m       -> disabled \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m     (if enabled) : org=ormastes, way=not, method=gh, level=severe    \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  5. SIMD         : \x1b[32m[enabled (true, default) | disabled (false)]\x1b[0m -> true\x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  6. GPU offload  : \x1b[32m[disabled (false, default) | app | org]\x1b[0m     -> false\x1b[36m│\x1b[0m
\x1b[36m└──────────────────────────────────────────────────────────────────────┘\x1b[0m
```

---

## 4. `spm deploy` — NPM-Like SPM Repository Deploy Menu

```text
\x1b[36m┌──────────────────────────────────────────────────────────────────────┐\x1b[0m
\x1b[36m│\x1b[0m \x1b[1mSPM Deploy to Registry Menu\x1b[0m  —  \x1b[33m@ormastes/my-tui-tool@0.1.0\x1b[0m          \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m  Target Registry : simple.official (https://github.com/ormastes/simple_registry)\x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  Auth Status     : \x1b[32mOK\x1b[0m (gh CLI + SPM_TOKEN verified)                  \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m  Checklist:                                                          \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m    [x] 1. Manifest & SemVer validated (0.1.0 -> keep / patch / minor)\x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m    [x] 2. Build & pack .spk + .sha256 (x86_64-pc-windows-msvc)       \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m    [x] 3. Local preflight verify (digest + sidecar)                  \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m    [ ] 4. Register namespace (@ormastes/my-tui-tool) if first publish\x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m    [ ] 5. Publish GitHub Release asset & open registry PR submission \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m  Actions: [b] Bump version  [p] Dry-run pack+preflight  [d] Deploy   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m           [r] Check/Run register  [a] Auth login        [q] Cancel   \x1b[36m│\x1b[0m
\x1b[36m└──────────────────────────────────────────────────────────────────────┘\x1b[0m
```

---

## 5. First-Select GPU Offload Prompt (`spm install` / First App Setup)

```text
\x1b[36m┌──────────────────────────────────────────────────────────────────────┐\x1b[0m
\x1b[36m│\x1b[0m \x1b[1mCompute Policy Setup — GPU Offload Opt-In (First Select)\x1b[0m             \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m Org: \x1b[33mormastes\x1b[0m   App: \x1b[33mide\x1b[0m (gpu_capable=true)                           \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m SIMD: \x1b[32mtrue\x1b[0m (default enabled)   GPU offload: \x1b[33mfalse\x1b[0m (default disabled) \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m  [1] \x1b[1mKeep GPU offload disabled (false)\x1b[0m for ide  [default]            \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  [2] \x1b[1mEnable GPU offload for this app only\x1b[0m (ormastes/ide -> true)     \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  [3] \x1b[1mEnable GPU offload for entire org\x1b[0m (ormastes/* -> true)          \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m  [4] \x1b[1mDisallow GPU offload for entire org\x1b[0m (ormastes/* -> false)       \x1b[36m│\x1b[0m
\x1b[36m└──────────────────────────────────────────────────────────────────────┘\x1b[0m
\x1b[32mSelect [1/2/3/4] (Enter = 1):\x1b[0m 
```
Once any option is selected, `gpu_configured: true` is persisted in `~/.config/simple/compute_policy.sdn` so future runs skip prompting cleanly.

---

## 6. Interactive Compute Policy Menu (`spm config compute` / `simple compute menu`)

```text
\x1b[36m┌──────────────────────────────────────────────────────────────────────┐\x1b[0m
\x1b[36m│\x1b[0m \x1b[1mSimple Compute Policy Manager (SIMD & GPU Offload)\x1b[0m                   \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────────────────────────────────────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m Default (~/.config/simple/config.sdn): simd=\x1b[32mtrue\x1b[0m  gpu_offload=\x1b[33mfalse\x1b[0m  \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────┬─────────┬─────────────┬───────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m Scope (Org / App)    \x1b[36m│\x1b[0m SIMD    \x1b[36m│\x1b[0m GPU Offload \x1b[36m│\x1b[0m Backend / Configured  \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────┼─────────┼─────────────┼───────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m org: ormastes        \x1b[36m│\x1b[0m \x1b[32mallow\x1b[0m   \x1b[36m│\x1b[0m \x1b[33mdisallow\x1b[0m    \x1b[36m│\x1b[0m probe (configured)    \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m   app: ide           \x1b[36m│\x1b[0m inherit \x1b[36m│\x1b[0m \x1b[32mallow\x1b[0m       \x1b[36m│\x1b[0m vulkan (configured)   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m   app: tiny-ping     \x1b[36m│\x1b[0m \x1b[33mdisallow\x1b[0m\x1b[36m│\x1b[0m disallow    \x1b[36m│\x1b[0m none (scalar)         \x1b[36m│\x1b[0m
\x1b[36m├──────────────────────┴─────────┴─────────────┴───────────────────────┤\x1b[0m
\x1b[36m│\x1b[0m [1] Edit global defaults (simd=true, gpu_offload=false)              \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [2] Toggle org policy (allow / disallow / lock gpu_offload & simd)   \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [3] Add or override per-app compute policy                           \x1b[36m│\x1b[0m
\x1b[36m│\x1b[0m [4] Reset defaults (simd=true, gpu_offload=false)      [q] Save/Quit \x1b[36m│\x1b[0m
\x1b[36m└──────────────────────────────────────────────────────────────────────┘\x1b[0m
```
