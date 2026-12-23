# The Windows MSVC bootstrap lane has no released compiler to start from

**Status:** OPEN (P2). Needs a release with a Windows MSVC package.

`config/bootstrap/windows-msvc.sdn`, lines 53 to 62, names the Phase 3 compiler of `rc-1.0.0-rc.75` and the Phase 4 compiler
of `rc-1.0.0-rc.71`, with hashes. Both releases and their tags are deleted.

- No script and no source file reads these lines (`stage3_rc_tag`, `stage3_spk_*`, `stage4_rc_tag`, `stage4_spk_*` and the
  two hashes; text search in `scripts`, `.github`, `src` and `test`). They document what was once verified.
- `resolve-bootstrap-compiler.shs` goes through the newest releases (`compiler_release: latest`) and accepts only packages
  named `*-windows-x86_64-msvc.spk` or `*-x86_64-pc-windows-msvc.spk`. On 2026-12-23 there are five releases, rc.78 to
  rc.82. Only rc.80 has a Windows package, `simple-bootstrap-1.0.0-rc.80-windows-x86_64.spk`; its name does not say MSVC,
  so the resolver does not take it.
- The lane may not start from the Rust seed (`allow_seed_fallback: false`, `min_phase: 3`). Without a compiler on the
  machine or in `SIMPLE_BOOTSTRAP_COMPILER` it stops.

Not run: the lane itself (no Windows host here). Read and compared only.

## Next step

Publish an MSVC package of Phase 3 or later, then write its tag, name and hashes into the file, or remove the ten lines
if nothing is going to read them.
