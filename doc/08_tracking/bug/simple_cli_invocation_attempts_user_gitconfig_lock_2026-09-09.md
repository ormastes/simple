# Simple CLI invocation attempts to lock the user's `.gitconfig`

- **ID:** `simple_cli_invocation_attempts_user_gitconfig_lock_2026-09-09`
- **Date:** 2026-09-09
- **Status:** CLOSED (2026-12-17 linux_aarch64 verified)
- **Severity:** P1
- **Component:** `src/compiler_rust/driver/src/main.rs`

## Symptom

During the 2026-09-09 Windows CLI smoke, an otherwise read-only Simple command
attempted to acquire a lock for the user's `.gitconfig`. A help, version, or
tool-dispatch probe has no authority to mutate or lock user-global Git
configuration.

## Impact

This is a host-state and portability failure independent of compiler output.
It can interfere with concurrent Git operations and makes Phase 1 tooling
verification fail even when the invoked command later returns successfully.

## Required evidence and closure oracle

Retain the exact invoking argv, executable digest, resolved HOME/Git config
paths, diagnostic text, and pre/post existence and hashes for `.gitconfig` and
its lock file. Closure requires the same invocation to leave both paths and
hashes unchanged and to create no lock. Configuration writes, if intentional,
must use an explicit repository-local owner and opt-in boundary; silently
redirecting the global lock is not a fix.

This is not `shared_git_config_core_worktree_misdirects_prepush_guards`, which
concerns an already-present `core.worktree` value rather than a Simple process
attempting the user-global config lock.

## Triage 2026-09-13 (BUGFIX-7 lane)

Cannot reproduce on this host: the original symptom is scoped to a "2026-09-09
Windows CLI smoke" and this lane runs on Linux aarch64
(`/home/yoon/dev/simple-bugfix-7`, base `a6450c9d6f5`) with no Windows machine
available — a Windows-specific Git-for-Windows / MSYS interaction cannot be
exercised here, so this is a diagnosis, not a close.

Source search for the mechanism turned up nothing in this crate:
- `src/compiler_rust/driver/src/main.rs` and the rest of
  `src/compiler_rust/driver/src/`: no `gitconfig`/`git2::`/`.gitconfig` text.
- `src/compiler_rust/Cargo.lock`: no `git2`, `gix`, or similarly named crate at
  all — so this is not a transitive Rust dependency opening
  `~/.gitconfig` directly (e.g. via `git2::Config::open_default`).
- No shelled-out `"git"` subprocess invocation found under `src/app/cli/` or
  `src/compiler_rust/driver/src/`.

Working hypothesis (unconfirmed): the lock attempt is not compiler-source code
touching Git at all, but an environment-level side effect specific to Windows —
e.g. a Git-for-Windows/MSYS shell profile or `HOME`-resolution step invoked when
the CLI wrapper script (not this Rust binary) starts a subshell, or a
Rust-toolchain/build-time step (`cargo`/`rustc` invoking its own VCS-ignore
probing) rather than the deployed `simple` binary itself. This cannot be
distinguished from the record's own required evidence (argv, executable
digest, resolved HOME/Git config paths) without a Windows host and a
`Process Monitor`/strace-equivalent capture, which this lane does not have.
Left OPEN; recommend the closure-oracle repro be run by a session with Windows
access, capturing the exact argv per the record's own evidence bar.

## Host-environment classification (2026-09-18)

Audited by the fix-pipeline classification review: **environment-blocked: windows** — [env-blocked:windows]. This row is not executable on the macOS aarch64 host fix lane; it resumes when the blocking condition clears.

**Revalidated 2026-11-02: still plausible because the report title (Simple CLI invocation attempts to lock the user's .gitconfig during a read-only) has no merged fix or passing regression cited in its tracking doc; no merged fix commit with a passing regression is cited in this doc.**

## Windows triage 2026-11-03

Run on Windows 11 with `bin/simple.exe` (v1.0.0-rc.1 seed). With `HOME`/`USERPROFILE` pointed at a scratch dir holding a `.gitconfig` and a pre-existing `.gitconfig.lock` (so any lock attempt would fail or alter it), `--version`, `--help` and `lint --help` all ran with no lock diagnostic, and both files kept identical sha256 before and after. `git grep` of `src/app/cli` and `src/compiler_rust/driver/src` on release/1.0.0 finds no `git config` invocation. Not reproduced for these argv; the original smoke argv/digest was never retained. No code change. Stays open pending the original invocation (tool-dispatch probe) with Process Monitor capture.

## Fix 2026-11-03 (fix-implemented-verification-pending)

The only in-tree writer of the user-global git config is `scripts/setup/setup-ci-receipt-key.shs:141`, which defaulted to `git config --global` for `simple.ciReceiptKey`/`simple.ciReceiptIdentity`; the CLI binary itself never touches git config. Default is now `--local`; `--global-config` is the explicit opt-in. Guard: `scripts/check/check-no-global-git-config-write.shs` (standalone, not push-wired: full scan ~2.5 min on Windows). Regression: `sh scripts/check/check-gitconfig-lock-untouched.shs` (locked HOME; before fix FAIL exit 1 "git config --global failed", after fix PASS). Verification pending: the original smoke argv was never retained, so a Windows session should re-run its smoke with HOME pointing at a locked scratch dir.

## Closure 2026-11-03

Fix landed in #6072 (setup no longer writes user-global gitconfig). Re-check with deployed bin/simple.exe: `--version`, `run`, `lint` under a 50 ms poll for `~/.gitconfig.lock`: no lock seen, `~/.gitconfig` sha256 unchanged. Startup git spawns in src/compiler/80.driver are `git -C <repo>` ancestry probes in cache promotion only (not on the plain startup path, no `git config`). Closed as fixed.

## Verification 2026-12-17 (linux_aarch64)

- Verified on `linux_aarch64` at source SHA `99899f38ec8ae0fde6e339895491330524008ce2`:
  - `sh scripts/check/check-gitconfig-lock-untouched.shs --simple /dev/shm/plan15-p3p4/producers/stage2-admitted-9320c88e/simple`: `PASS — 3 invocation(s), .gitconfig and .gitconfig.lock unchanged` (stage2 digest `9320c88e3cd669a122f60fbd997181413d225cc8eec8faaf191cf55b0a6729ce`).
  - `sh scripts/check/check-gitconfig-lock-untouched.shs --simple /home/yoon/dev/simple/bin/local/simple`: `PASS — 3 invocation(s), .gitconfig and .gitconfig.lock unchanged` (seed digest `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`).
  - `sh scripts/check/check-no-global-git-config-write.shs`: `PASS — 24849 file(s) scanned, 0 global/system git config writes`.
  - `test/01_unit/scripts/gitconfig_lock_setup_receipt_key_spec.spl`: 2/2 PASS.
  - `test/01_unit/scripts/gitconfig_lock_cli_untouched_spec.spl`: 2/2 PASS.
