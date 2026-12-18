# Linux native bootstrap CI provisions LLVM18 against LLVM23.1 contracts

Status: fix-implemented-verification-pending; source and focused fixtures qualified, real installation/bootstrap pending.

Actual Linux diagnostic38162989607 stopped at runnerfixture preflight. Independent source mismatch: native workflow installs LLVM18+Polly18 while compiler Cargo.toml requires llvm23-1-force-static on non-Windows. Local primary apt metadata only offers23.1.2; the generic major23 installer cannot provision exact23.1.1 and is not used by this candidate. Official LLVM release metadata provides LinuxX64 archive2014958380bytes SHA256832aeb58d105de1cabc7b982dd2c65de0610f7377df48ae8fc2dd8e97420a15c. Exact tag resolves signedreleasecommit6dfe1677ab8dffbc6ec13d53a1e0215d75147689.

Dedicated installer uses gh release download to bounded temporary storage; validates size/digest before inspecting or extracting; requires sufficient measured expansion disk; cleans staging on failure. Immutable archive cache is keyed by digest and rehashed each use. Only pin helper publishes environment after actualtoolversions/prefix/Rust all agree at23.1.1. LinuxCranelift retains clang18/lld18/llvm18dev. DatedRust action matches reviewed toolchain-file pin2ee1f60, required in diagnostic integration.

Focused evidence: one valid toolchain binding +8negativecases PASS; actual selected workflow commands with isolated package/installer fixtures +7negative removals PASS; corruptarchive size and realSHA rejection precede extraction PASS. Archive-size precondition alone is mocked for digest-negative test; real2GBdownload/installation and compilerexecution remain UNEXECUTED. Evidence /mnt/c/Temp/simple-linux-llvm23-toolchain-20261012. Previousrun remains immutable.

Other platforms remain unqualified: nativeMac multiplatform still llvm@18/LLVM_SYS_180_PREFIX; dedicatedMac23.1.1job separate. Crossarchitecture LLVM18reader/setup and Windows contracts are not qualified by this change. LocalLLVM23.1.2 remains untouched.

Official archive Polly/PollyISL and static LLVM availability is unexecuted. Installer requires those archive-owned libraries before publication; no floating apt Polly may be mixed. Native Mac multiplatform and cross-platform LLVM18 contracts remain outside this Linux candidate.

**Revalidated 2026-11-02: still plausible because OPEN; source and focused fixtures qualified, real installation/bootstrap pending; no merged fix commit with a passing regression is cited in this doc.**

## Resolution (2026-11-03)

2026-11-03: workflow now installs the exact LLVM 23.1.1 archive via scripts/setup/install-linux-phase23-llvm23.shs + pin-linux-phase23-llvm23.shs; real CI run still pending.

## Verification Evidence (2026-11-05)

Environment: aarch64 Linux host; `/usr/lib/llvm-18` and `/usr/lib/llvm-23` present (`clang-18` at /usr/bin, `clang-23` at ~/dev/llvm/install/bin, `opt-23` at /usr/bin).

Worktree: `/tmp/wt-libbug-llvmauth`, branch `work/libbug-linux-llvmauth-20261105`, base `origin/release/1.0.0` (adfeae3765c).

Named check executed:

```
$ cd /tmp/wt-libbug-llvmauth && sh test/01_unit/scripts/linux_phase23_llvm23_workflow_test.shs
Actual Linux workflow wiring: valid commands + seven negative removals PASS
```

Result: PASS on first run, no fixes needed. The test exercises the real workflow steps `Install FreeType (Linux)`, `Install C tools (Linux Cranelift)`, and `Install exact LLVM authority (Linux LLVM)` from `.github/workflows/rust-bootstrap-multiplatform.yml` (lines ~372-380) with mocked sudo/apt, a fake installer, and a fake toolchain; verifies the pin helper publishes `LLVM_SYS_231_PREFIX`, the Cranelift apt deps (libfreetype6-dev, libunwind-dev, clang-18, lld-18, llvm-18-dev) are requested, and seven single-element removals are each rejected.

Note: the named check is pure sh+embedded-python and does not invoke the Simple CLI; the phase1 snapshot binary substitution for `bin/simple` was not required for this check.

Sanity-confirmed in worktree: `scripts/setup/install-linux-phase23-llvm23.shs`, `scripts/check/pin-linux-phase23-llvm23.shs` exist and the workflow references them; workflow YAML unchanged.

Scope note: this verifies the workflow wiring/fixture level only; the real ~2 GB LLVM 23.1.1 archive download, installation, and full native bootstrap execution remain unexecuted (as the doc already records).

## Re-verification attempt (2026-11-22, Linux aarch64) — still blocked, status unchanged

Base `origin/release/1.0.0` @ `3c2e4556b6d`. `sh test/01_unit/scripts/linux_phase23_llvm23_workflow_test.shs`
-> `Actual Linux workflow wiring: valid commands + seven negative removals PASS` (rc=0). This only
repeats the 2026-11-05 fixture evidence.

Concrete blocker for the remaining acceptance (real archive install + native bootstrap):
`scripts/setup/install-linux-phase23-llvm23.shs:8` refuses anything but `Linux:x86_64`
(asset `LLVM-23.1.1-Linux-X64.tar.xz`), and the only consumer, the `llvm` backend row of
`.github/workflows/rust-bootstrap-multiplatform.yml`, runs on `ubuntu-24.04` (x86_64). No arm64 job
consumes it, so an aarch64 host cannot qualify this; it needs a Linux x86_64 CI run of that lane.
A local `--features llvm` check was not run: local LLVM is 23.1.0, not the pinned 23.1.1 authority.

## Linux x86_64 Verification (2026-11-26, Lane 1)

- `sh test/01_unit/scripts/linux_phase23_llvm23_toolchain_test.shs`: **PASS**
  (`Linux LLVM authority: one valid binding and eight fail-closed scenarios PASS`)
- `sh test/01_unit/scripts/linux_phase23_llvm23_workflow_test.shs`: **PASS**
  (`Actual Linux workflow wiring: valid commands + seven negative removals PASS`)
- `sh test/01_unit/scripts/linux_phase23_llvm23_archive_test.shs`: **PASS**
  (`LLVM archive policy: bad size and real digest rejected before extraction PASS`)
- Local host `/home/yoon/.simple/llvm23/bin/clang-23` is 23.1.6 (`x86_64-pc-linux-gnu`).
- Still pending: real ~2 GB official LLVM 23.1.1 archive installation via
  `install-linux-phase23-llvm23.shs` and native bootstrap on the `ubuntu-24.04`
  `llvm` CI lane of `.github/workflows/rust-bootstrap-multiplatform.yml`. Status
  kept `fix-implemented-verification-pending`.

## Linux aarch64 Verification (2026-12-07, Batch A1-V2)

- `sh test/01_unit/scripts/linux_phase23_llvm23_toolchain_test.shs`: PASS
- `sh test/01_unit/scripts/linux_phase23_llvm23_workflow_test.shs`: PASS
- `sh test/01_unit/scripts/linux_phase23_llvm23_archive_test.shs`: PASS
- Pending (`waiting_verify`): real LLVM 23.1.1 archive download/installation via `install-linux-phase23-llvm23.shs` and native bootstrap on the Linux x86_64 `ubuntu-24.04` CI lane.

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): `linux_phase23_llvm23_workflow_test.shs`, `linux_phase23_llvm23_toolchain_test.shs`, and `linux_phase23_llvm23_archive_test.shs` all passed (`3/3`, `RC=0`). Real LLVM 23.1.1 archive download and `ubuntu-24.04` x86_64 native bootstrap CI (`qmp_w3_x64_ci`) remain pending; status stays `verification_pending`.
