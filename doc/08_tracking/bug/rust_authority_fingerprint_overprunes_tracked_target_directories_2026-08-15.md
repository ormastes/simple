# Rust authority fingerprint over-prunes tracked `target` directories
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** open follow-up; pre-existing provenance coverage gap, not the
current Stage-2 publication blocker.
**Observed:** 2026-08-15.

`bootstrap_stage3_seed_inputs_fingerprint` prunes every directory named
`target`. That excludes legitimate tracked source inputs such as
`src/compiler_rust/vendor/cc/src/target/*.rs` and driver target fixtures, not
only Cargo's generated `src/compiler_rust/target` tree.

The generated-output fix for `compiler/build` and `compiler/.simple` deliberately
does not expand into this distinct category after its focused test passed.
A separate bounded change should anchor target pruning to the canonical Cargo
output root and add a sentinel proving nested vendored `target` source changes
alter the authority fingerprint, while the top-level Cargo target output does
not.

Provider token usage and comparable completed-bug average: unavailable.



---

## Lane disposition 2026-11-13 (p3-misc-b)

pre-existing provenance coverage gap per in-file status; owner: Rust-authority lane.

## 2026-11-29 p3we lane — fix present, verification pending

The fix landed in a9be011658e (2026-10-27): `bootstrap_stage3_seed_inputs_fingerprint`
(`scripts/check/lib/bootstrap-stage3/authority.shs`) anchors the prune to the canonical Cargo
output root and hashes nested vendored `target/` source. Pinned by
`scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs`. On this Windows host that
self-test did not complete (fails at `hash-cargo-path-dependencies` after the 300s timeout;
Git Bash process-spawn cost), so the assertions never ran here. Needs a Linux/fast-host run.

## Update 2026-11-29 (Lane 2C vp-linux-scripts)

Verified on Linux aarch64 (`6.17.0-1032-nvidia`) in `/tmp/p3-app-vp-linux-scripts-20261129`:
- `sh scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs`: `STATUS: PASS bootstrap-stage3-seed-target-pruning-self-test` (exit 0, 1.922s).
- Confirms `bootstrap_stage3_seed_inputs_fingerprint` prunes only canonical Cargo output roots (`src/compiler_rust/target` and direct dependency `target/`), while hashing nested vendored/dependency `target/` sources and prefix lookalikes.
- Status: `closed`.
