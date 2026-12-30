# The Windows MSVC bootstrap lane has no released compiler to start from

**Status:** VERIFICATION_PENDING (P2). Dead deleted-release lines removed; live resolver check still needs a published Windows MSVC Phase 3+ package.

`config/bootstrap/windows-msvc.sdn` previously named the Phase 3 compiler of `rc-1.0.0-rc.75` and the Phase 4 compiler
of `rc-1.0.0-rc.71`, with hashes (lines 52 to 61). Both releases and their tags were deleted, and zero callers across
`scripts/`, `.github/`, `src/`, `test/`, and `config/` read those eight keys (`stage3_rc_tag`,
`stage3_bootstrap_sha256`, `stage3_spk_asset`, `stage3_spk_sha256`, `stage4_rc_tag`, `stage4_cli_sha256`,
`stage4_spk_asset`, `stage4_spk_sha256`).

- 2026-12-26 cleanup: removed the ten dead lines from `config/bootstrap/windows-msvc.sdn` (keeping `stage3_cli_role`,
  `stage4_cli_role`, `compiler: auto`, `compiler_release: latest`, `min_phase: 3`, and `allow_seed_fallback: false`).
  Added config schema and dead-tag guards to `test/01_unit/scripts/resolve_bootstrap_min_phase_test.shs`.
- `resolve-bootstrap-compiler.shs` goes through the newest releases (`compiler_release: latest`) and accepts only packages
  named `*-windows-x86_64-msvc.spk` or `*-x86_64-pc-windows-msvc.spk`. Checked via `gh release list` / `gh release view`
  on 2026-12-26 across `rc-1.0.0-rc.78`..`rc.85`, `tools-1.0.0-rc.82`/`84`/`84.2`, and `sdk-1.0.0-rc.1`: only `rc.80`
  (`simple-bootstrap-1.0.0-rc.80-windows-x86_64.spk`) and `rc.84` (`simple-bootstrap-1.0.0-rc.84-windows-x86_64.spk`)
  ship a Windows bootstrap `.spk`, and neither asset name carries the `msvc` suffix. The `tools-1.0.0-rc.84*` releases
  ship `simple-tools-*-windows-x86_64.tar.gz`, not bootstrap SPKs.
- The lane may not start from the Rust seed (`allow_seed_fallback: false`, `min_phase: 3`). Without a compiler on the
  machine or in `SIMPLE_BOOTSTRAP_COMPILER` it stops.

## Next step

Publish a `*-windows-x86_64-msvc.spk` or `*-x86_64-pc-windows-msvc.spk` package of Phase 3 or later and live-test
`scripts/bootstrap/resolve-bootstrap-compiler.shs --platform x86_64-pc-windows-msvc --config config/bootstrap/windows-msvc.sdn`.
