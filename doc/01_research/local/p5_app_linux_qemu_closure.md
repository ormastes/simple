# Local Research — Phase 5 (`P5`), Bootstrap P5 & App Bug/TODO Closure on Linux (`thor`) + QEMU

**Date:** 2026-12-16  
**Baseline:** `origin/release/1.0.0` @ `515b8bb723bee515e18823fc1825327427dda8e2`  
**Host:** `thor` (`Linux aarch64`, 14 cores, 122 GiB RAM, 0 swap)

---

## 1. Phase 5 Entrypoints & Build Surface

1. **Protected Phase 5 Script (`scripts/bootstrap/phase5.shs`):**
   - Stage-5 tools (`P5_TOOLS`): `simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`.
   - Essential apps (`P5_APPS`): `devhub`, `caret`, `postgres_mimic_server`, `simple_web_server`.
   - Backend dynlibs on `linux`: `c`, `wasm`, `vulkan`, `cuda`, `hip`, `opencl`, `lean`, `lua`, `vhdl`.
   - `phase5.shs --path-check` passes (`17` actions ALIVE, `status=PASS`); `scripts/check/check-phase5-backend-dispatch.shs` passes (`2993` compiler sources checked).
2. **Essential App Verification Wrapper (`scripts/check/check-bootstrap-essential-apps.shs`):**
   - Drives native builds and SSpec suites for `devhub`, `caret` (`check-llm-caret-native-closure.shs`), `postgres_mimic_server` (`build-postgres-mimic-server-native.shs` + DB server/durability/security specs), and `simple_web_server` (`build-simple-web-server-native.shs` + config/security specs).
3. **GitHub RC Binary & Tooling Release Pipeline (`scripts/release/publish-local-tools-rc.shs`, `fetch-gh-tools-rc.shs`, `cross-compile-platform-tools.shs`):**
   - Published `rc-1.0.0-rc.74` supplies `simple-bootstrap-1.0.0-rc.74-linux-aarch64.spk` (`sha256: 8481e8246cebc4c4b5e422fd22e372d6d470fce4879c21955b2866554c18bd1c`) containing Phase-3b `bin/simple-runtime` (`sha256: ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) verified against `PROVENANCE.sdn` (`target_commit: da3618d33f3e1bd44482cfab9abe8398bf0c1505`).
   - `tools-1.0.0-rc.76` and `tools-1.0.0-rc.76.1` contain `windows-x86_64-msvc` archives only; no `linux-aarch64` tools tarball is published yet.

## 2. Tracking DB & Gate Invariants Observed

- `bug_db.sdn` is frozen; all bug updates live in per-ID shards `doc/08_tracking/bug/db/<id>.sdn` + `.csm`.
- `sh scripts/check/bug-db-shard.shs count` reports `237` open bugs (`4` without active TODO at baseline: `bootstrap_rss_guard_single_slow_sample_fatal_2026-12-16`, `receiver_copy_write_warning_gaps_2026-12-15`, `selfhost_plain_fn_receiver_not_value_copy_2026-12-15`, `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16`).
- `scripts/check/check-bug-close-evidence.shs` (`CU-015`) requires every bug transitioning into `fixed` or `closed` to record `close_evidence reproducer=<path1>_spec.spl prevention=<path2>_spec.spl` in `bug_investigation_logs`, with two distinct existing files.
- `scripts/check/check-fix-has-two-specs.shs` requires every `fix(` commit touching `.spl` product code to touch two distinct specs: one reproducer and one prevention (`class|detection|generalization|regression|property|sweep|fails_closed`).
- `scripts/check/check-bug-records-not-truncated.shs` forbids truncating historical `doc/08_tracking/bug/*.md` lines.
