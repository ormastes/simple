# Deployed Simple checker crashes on StarFive implementation files

Status: VERIFICATION PENDING — `simple check` passes (`RC=0`, zero signal) on `linux_x86_64` pure-Simple `PHASE=2` (`sdk-1.0.0-rc.1`) and `PHASE=1` (`rc-1.0.0-rc.87`) across `ramfs.spl` and all StarFive `.spl` files; awaits an admitted Stage-4 (`PHASE=4`) `x86_64` Linux full CLI per `crit_l9_check_ramfs`. The JH7110 board is not needed for this report (2026-12-27)

- Date: 2026-08-15
- Command: `bin/simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl ...`
- Executable: `/home/yoon/simple/release/x86_64-unknown-linux-gnu/simple`
- SHA-256: `04a38e21d6fbd86149d46d3ee2d761349f8ad29b02c5037a8eb589b6a1b9e4e0`
- Result: exit 139 while checking the first file, before any source diagnostic.

This reproduces the already-known deployed self-host environment-write/miscompile class referenced by `scripts/lib/simple-compiler-select.shs`. It blocks running the generated SSpec through the deployed full CLI. It no longer blocks the board build or physical acceptance: a provenance-admitted pure-Simple Stage 3 compiler builds the ELF, and the canonical contract/self-test/live checker passes. Do not use the Rust seed as a substitute for repairing the deployed full CLI.

---

## Host audit 2026-08-17

The recorded executable path is an **x86_64 Linux host runtime**, not a binary
running on the StarFive board. The earlier RISC-V-hardware classification was
incorrect. On the current x86_64 host the historical SHA-256 artifact is not
present, so the exact exit-139 artifact cannot be replayed. Invoking the release
wrapper instead fails closed at its bounded identity probe because no deployed
x86_64 runtime is installed; it does not reproduce the crash.

The source tree contains the scalar HIR metadata transport repair used by the
Stage 3 exit-139 investigation: array-literal lowering calls
`copy_local_hir_type_metadata`, whose implementation rejects nil and staged
raw-zero sentinels. The release wrapper now also refuses recursive delegation
instead of silently executing the Rust bootstrap seed. The adjacent regression
in `compile_delegation_wrapper_loop_spec.spl` pins that pure-Simple-only
acceptance invariant.

Remaining evidence is deliberately split:

- Rebuild and deploy an x86_64 pure-Simple runtime, record its provenance, and
  rerun the original `check` command to close the host crash report.
- Run the canonical live checker on physical JH7110 hardware to close the
  board acceptance gate. Host success must not be presented as device evidence.

## Triage 2026-09-13 (BUGFIX-7 lane)

Out of lane: remaining work needs an x86_64 self-hosted runtime rebuild (none
available; this host is aarch64 with only the Rust seed) and physical JH7110
board access. No change made. Binary: `bin/release/aarch64-unknown-linux-gnu/simple` (Rust seed, sha 3d120a6f).

**Revalidated 2026-11-02: still plausible because PARTIALLY FIXED / host source fixed; redeployed x86_64 and physical JH7110 evidence pending; no merged fix commit with a passing regression is cited in this doc.**

## 2026-11-03 status: fix-implemented-verification-pending
Host source fix landed (see status above). Pending: redeployed x86_64 binary and physical JH7110 serial/SSH transcript (board-runnable rule).


## 2026-12-27 Linux x86_64 verification (Carbon Lane X2)

Verified on `Linux amd-amd-128gb x86_64` at `origin/release/1.0.0` (`7ee15a9dc13ed409dfabe4ec678a25c9cb26eff1`, containing `75268f7c578`):

- **Published compiler inventory:** Audited `rc-1.0.0-rc.78`..`rc-1.0.0-rc.88`, `tools-1.0.0-rc.86`, `sdk-1.0.0-rc.1`, and local `bin/release/x86_64-unknown-linux-gnu/GH_RC_DEPLOY.sdn`. Every published `linux-x86_64` phase-ladder RC (`rc.78`..`rc.87`) is `PHASE=1`, and `sdk-1.0.0-rc.1` (`simple-sdk-1.0.0-rc.1-linux-x86_64.spk`, `bin/simple-runtime` SHA-256 `88362a0dfec5d06df925bb4969e0f0a9960f198fcaeae3c42c639c1c133109cd`, built from `326a168f67b38ac11a5b5b9ad43e13166c20d829`) is `PHASE=2` — the highest-phase published pure-Simple `linux-x86_64` full CLI. No `Stage-4` (`PHASE=4`) `linux-x86_64` full CLI exists yet.
- **Host `check` verification (`SIMPLE_FILE_WORKERS=1`):**
  - `sdk-1.0.0-rc.1` (`PHASE=2`) `simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl` -> `OK`, `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))`, **`RC=0`** (`17.161s`, zero signal/segfault).
  - `rc-1.0.0-rc.87` (`PHASE=1`, `bin/simple-runtime` SHA-256 `55e1303c464c2fba48e42ff93d42c61c0e8c6be304ea3d6ad8e024b710bbd55c`) `simple check src/lib/nogc_async_mut/fs_driver/ramfs.spl` -> `OK`, **`RC=0`** (`9.518s`, zero signal/segfault).
  - `sdk-1.0.0-rc.1` (`PHASE=2`) `simple check` across all 10 `ramfs.spl` + StarFive `.spl` implementation files -> `OK` (`10 file(s)`, **`RC=0`**).
  - `scripts/lib/simple-compiler-select.shs` positive capability probe -> **`RC=0`** on both `sdk-1.0.0-rc.1` and `rc-1.0.0-rc.87`.
- **Regression & prevention specs:**
  - `test/01_unit/compiler/driver/compile_delegation_wrapper_loop_spec.spl`: **9/9 PASS** (`--mode=interpreter`).
  - `test/01_unit/compiler/driver/starfive_check_ramfs_prevention_spec.spl` (new): **4/4 PASS** on pure-Simple `PHASE=2` (`sdk-1.0.0-rc.1`), `PHASE=1` (`rc-1.0.0-rc.87`), and `--mode=interpreter`.
- **Evidence:** `doc/08_tracking/evidence/x86_64_x2_starfive_check_2026-12-27.md`. Held `verification_pending` strictly until an admitted Stage-4 (`PHASE=4`) `linux-x86_64` full CLI satisfies `crit_l9_check_ramfs` (`stage=stage4`).
