# tools/ Manifest

Declares allowed entries under `tools/` (developer tooling, not part of the
compiler or stdlib). Enforced by `scripts/check-workspace-root-guard.shs`.

## Allowed Entries

| Entry | Description |
|---|---|
| `browser_verify` | Four-pillar browser verification CLI tools (`simple_js_shell.spl`, `golden60_compare.spl`, `smoke_crawler.spl`) |
| `chrome-live-bitmap` | Chrome-based live bitmap capture harness |
| `claude-plugin` | Claude Code plugins (codex-research, dev, gemini-ui-design, sstack, verify-agent, marketplace + cmm-lsp/obsidian-search manifests) |
| `docker` | Dockerfiles for cross-language perf and test-isolation containers |
| `electron-live-bitmap` | Electron-based live bitmap capture harness |
| `electron-shell` | Electron desktop shell |
| `electron-wasm-gui-exec` | Electron WASM GUI execution harness |
| `gui_perf_bench` | Cross-toolkit GUI perf benchmark harness (GTK/JS/Python) |
| `jupyter` | Jupyter integration |
| `lsp-mcp-registry` | LSP MCP server registry metadata |
| `mcp-registry` | MCP server registry metadata |
| `node-render-bitmap` | Node.js render-to-bitmap harness |
| `parity` | Generate and verify the Chrome component renderer fixture manifest |
| `pixel_compare` | Pixel comparison tool |
| `ref_crypto` | Reference crypto implementations |
| `tauri-live-bitmap` | Tauri live-bitmap capture harness (WKWebView snapshot backend) |
| `tauri-shell` | Tauri 2 mobile/desktop shell (iOS + Android + desktop) — see `doc/07_guide/platform/mobile/tauri_mobile_guide.md` |
| `theme-four-config` | Generator, contrast table and capture tools of the liquid/glass theme configs |
| `web-render-backend` | Web rendering backend harness |
| `workspace_confinement` | Native OS worker write-confinement helper (Linux Landlock ABI >= 3) |
| `FILE.md` | This manifest |
