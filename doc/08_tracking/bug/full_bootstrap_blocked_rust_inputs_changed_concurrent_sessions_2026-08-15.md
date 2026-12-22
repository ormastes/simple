# Full bootstrap blocked: Rust inputs changed mid-build (concurrent sessions)

**Status:** VERIFICATION_PENDING — symlink/path-check repair (`pwd -P`, exit 70) and bootstrap hash gate PASS on `linux_aarch64`; Stage-0 `--full-bootstrap` verification via symlinked root remains blocked while concurrent Cargo slot is held.
## Obsolete 2026-09-16 — one-off 2026-08-15 shared-worktree concurrent-session environment; guard correct, no code defect

Reviewed in the 2026-09-16 bug-ledger normalization pass. Kept for history;
the subject is removed, superseded, or duplicated elsewhere in the ledger.

Date: 2026-08-15. Session: sole temporary build owner attempting to replace the
seed-masquerading `bin/simple` with a self-hosted binary.

## State before
- `bin/simple` -> `bin/release/x86_64-unknown-linux-gnu/simple` (59,356,648 B,
  mtime 2026-08-15 00:50) printed the Rust-seed WARNING banner — a seed copy at
  the self-hosted path (the exact anti-pattern bootstrap.md warns about).
- No Rust seed existed at `src/compiler_rust/target/bootstrap/simple`.
- Native cache effectively cold (6 `.o`).

## Attempts and exact errors
1. `bin/simple build bootstrap` (seed): Stage 1 FAILED —
   `error: native-build worker timed out after 180s before producing a binary.`
2. `scripts/bootstrap/bootstrap-from-scratch.sh --deploy`:
   `bootstrap-policy-error: reason-receipt-required` (exit 64). Fixed by a
   canonical receipt (`reason=seed-missing`, target `//bootstrap:stage4`).
3. Silent exit 1: the wrapper computes `repo_root` with logical `pwd` while
   `bootstrap-stage3-provenance.shs` uses `pwd -P`; invoking through the
   symlink `/home/ormastes/dev/pub/simple -> /mnt/data/worktrees/simple-main`
   makes the facade's self-path check `return 1` with no message. Workaround:
   invoke with physical cwd/PWD. (Wrapper bug worth its own fix: fail loudly.)
4. `--full-bootstrap --deploy` from physical path: cargo seed build ran
   (~30 min), then:
   `error: Rust inputs changed during full bootstrap; refusing to publish a stale seed`
   (wrapper exit 1). Root cause: other agent sessions are concurrently editing
   `src/compiler_rust/**` in this shared working tree (git status shows ~15
   modified Rust files, changing during the run). The guard is correct; the
   environment cannot currently satisfy it.

## Stage reached
Stage 0 (Rust seed build) completed compiling but was refused publication; no
Stage 1/2/3/4 was reached. `bin/simple` remains the seed
(sha256 06548f16a4455743e45f1fb117f0110ab77511ac2b6926f4b2fb9d34cb78a477,
59,369,576 B, mtime 2026-08-15 01:03 — note: replaced by another session
mid-run; still prints the seed banner).

## Unblock conditions
- Quiesce concurrent `src/compiler_rust/**` edits (single-writer window), or
- run the full bootstrap from a snapshot/worktree pinned to a commit, then
  deploy the resulting binary back.

Logs: rust-seed-build logs under
`build/bootstrap/logs/x86_64-unknown-linux-gnu/`; session logs in scratchpad
`boot4.log`/`boot5.log`.


## Verification Update (2026-12-17, carbon-p2w5, CODE_SHA=deb787b9810775262247e0bf56462cd9766c2be5)

- `sh scripts/check/fast-verify-bootstrap-scripts.shs --hashes-only`: PASS (`9` protected scripts, `RC=0`).
- Symlinked repo-root `scripts/bootstrap/bootstrap-from-scratch.sh --path-check`: PASS (`PATH_CHECK_RC=0`, `pwd -P` resolution + exit 70 repair verified).
- Disposition: remains `verification_pending`; live Stage-0 Cargo `--full-bootstrap --deploy` verification is barred while `P2-3` holds the Cargo build slot.

## Verification Update (2026-12-22, Wave O2, `BASE=e884b5cb2911625f48d82396a800d86e74ad9ae2`)

- `scripts/bootstrap/bootstrap-from-scratch.sh` retains `pwd -P` and `exit 70` consistently (lines 22-23, 46, 63, 158, 375-376, 427, 441, 1642-1643, 1702, 2344).
- `SIMPLE_BIN=<wave-o-base-seed> sh scripts/check/fast-verify-bootstrap-scripts.shs --hashes-only`: PASS (`9` protected bootstrap scripts, `RC=0`).
- Symlinked repo-root `scripts/bootstrap/bootstrap-from-scratch.sh --path-check`: PASS (`PATH_CHECK_RC=0`, `actions=25`).
- Disposition: HELD `verification_pending`; `full_bootstrap_quiescent_symlink_run` (`stage0`, `native`, `cargo`) remains `not_run` (`artifact_digest=""`).
- Evidence: `doc/08_tracking/evidence/wave_o2_simple_fixes_and_vp_2026-12-22.md`.
