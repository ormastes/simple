# Simple Caret (`src/app/llm_caret/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-caret-suite (`main` at `7ede189701aeff7482726d25ad558dedd13d9767`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `8e3dd3504bc1cf4c263bd4ae5073d56bcc874e1e` (954 files)
- **Catalog entry:** `simple-caret-suite` in `ormastes/simply` (`PR #14`, `65b4321e2d6793585a11067f18daad9e0c0fc230`)
- **Package manifest in destination:** `package.sdn` + `packages/simple-caret/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-caret-llm-caret`) in `config/check/frozen_migrated_sources.sdn`; `plan12` P5-S1 release-1.0.0 fixes must carry `Allow-Frozen-Legacy-Update: simple-caret-llm-caret` and forward-port to `ormastes/simple-caret-suite`.
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):**
  - `src/app/llm_caret/agent_plan.spl` -> `compile --format=smf` PASS (`exit 0`, `sha256: ca49d8c1dfa49fbe8dbbeda8d07d15c481eb5e2d86f83a13c5582835370296e3`)
  - `tests/standalone_suite_check.spl` -> PASS (`exit 0`, `sha256: 0e3c7932ec44a871864060f21c01db56794245fb9f1a91381d15aadb29e24991`)
- **Phase 2 prerequisites (retained intact during Phase 1):**
  - Inbound callers: `src/app/buildrunner/*` (`workbench/distributed_grant_verification_v2.spl`), `src/app/image_to_markdown/*`, `src/app/spipe/image_read/*`, `src/app/editor/profile_plan.spl`, `src/compositions/core_host_slim/app/llm_caret/cs_gui_surface.spl`, `src/app/cli/{_CliMain/main_and_help,bootstrap_check,command_registry}.spl`.
  - Outbound compiler import: `src/app/llm_caret/finish_review_v1.spl` -> `compiler.semantics.lint.implementation_comment`.
  - Stage-2 & lib packs: `scripts/bootstrap/stage2-build-input-app-dirs.txt`, `config/build/caret_suite_lib_packs.sdn`.
