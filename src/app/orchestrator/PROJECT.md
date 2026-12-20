# Simple Orchestrator (`src/app/orchestrator/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-caret-suite (`main` at `7ede189701aeff7482726d25ad558dedd13d9767`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `8e3dd3504bc1cf4c263bd4ae5073d56bcc874e1e` (49 files)
- **Catalog entry:** `simple-caret-suite` in `ormastes/simply` (`PR #14`, `65b4321e2d6793585a11067f18daad9e0c0fc230`)
- **Package manifest in destination:** `package.sdn` + `packages/simple-orchestrator/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-caret-orchestrator`) in `config/check/frozen_migrated_sources.sdn`; `plan12` P5-S5 maintenance fixes must carry `Allow-Frozen-Legacy-Update: simple-caret-orchestrator` and forward-port to `ormastes/simple-caret-suite`.
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):**
  - `src/app/orchestrator/caret_session_codec_v1.spl` -> `compile --format=smf` PASS (`exit 0`, `sha256: 94321de3fc449a280f92d736d08ea53c611f89a0be86774eb87e22e26ef171e7`)
- **Phase 2 prerequisites:**
  - Outbound compiler imports: 0.
  - Inbound parent caller: `src/app/cli/orchestrator_entry_v1.spl` and `optional_tool_dispatch_v1.spl` (`orchestrator` -> `simple-orchestrator` binary dispatch once external Stage-4 packaging is qualified).
