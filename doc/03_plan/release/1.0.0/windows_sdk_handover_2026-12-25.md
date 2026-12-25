# Windows SDK handover (2026-12-25)

Goal: the Simple SDK for Windows can be downloaded through `spm` and the Simply page.

**State at 15:30 KST:** not reached. No Windows SDK is published. Local work was
stopped on the owner's request. What is left is one unlanded code branch, one good
pair of hosted compiler builds, and the SDK release itself. None of it needs a
large local build.

## Remaining work

| # | Item | State | Next action |
|---|---|---|---|
| 1 | SDK publish and download code | Local commits only, not reviewed, not pushed | Finish, test, review, land |
| 2 | Linux and Windows compilers from one commit | No usable pair | Let one pair of `phase-ladder.yml` runs finish |
| 3 | SDK release, then a real download test | Blocked by 1, 2 and the version decision | Dispatch `sdk-release.yml` |
| 4 | Second review of the README and logo changes (already landed) | No result found; the scheduled job is gone | Run once |

## Owner decisions

- **Decided 2026-12-24:** the first Windows SDK may ship without SMF support.
- **Open: SDK version.** Recommended: `1.0.0-rc.2` with Linux and Windows together.
  `sdk-1.0.0-rc.1` is Linux only and immutable, and every receipt in a release must
  share one source revision. #20445 already lets the gate accept rc.2 without SMF,
  but the owner has not confirmed the version in this session.
- **Open: who runs the SDK builds.** Another session dispatches ladders and published
  rc.1. The question on #20410 has no answer. Settle this before dispatching, so that
  two releases do not collide.

## Item 1: SDK publish and download code

These commits exist only on the Windows host, in `C:/dev/keep/wt-sdk-path`, branch
`work/sdk-publish-path`:

- `649719f0efb`: publish and find SDK packages from real release data (`spm`
  install, downloads manifest writer, `sdk-release.yml`, two bug records).
- `9274476c1a6` (WIP, on top; branch base `ddef0dcee04`): `assemble-sdk-spk.shs` copies `libunwind.dll` next to the
  Windows executables that import it and refuses when it is missing. It also adds the
  bug record `seed_built_run_bad_smf_prints_nil_2026-12-25`.

Test evidence:

- An earlier version of the first commit (`2676e4b551d`, before the last rebase)
  passed its five specs, lint of both changed `.spl` files, the seal check and the
  downloads check.
- The last SDK qualification self-test was stopped part-way, so it has no result.
- **Nothing was run on the WIP commit.** Its new self-test cases are written but unproven.

To finish:

1. Rebase on `release/1.0.0` and look for overlapping SDK changes.
2. Run the `assemble-sdk-spk.shs` and `qualify-sdk-install.shs` self-tests, the specs
   `spm_sdk_install`, `spm_sdk_fetch_all`, `tools_gh`, `sdk_downloads_manifest` and
   `sdk_platform_plan`, and lint.
3. Check that `sdk-release.yml` hands the DLL over with the compiler. Near line 705 it
   looks for `simple.exe` only. The Windows MSI builder was not checked either.
4. Review, then land by PR.

Known Windows qualification failures, not fixed by this branch:

- **Gate 3:** `scv-task-environment-drift`. `qualify-sdk-install.shs` hashes the POSIX
  environment, while the native program sees converted paths.
- **Gate 4:** `native-build` cannot find `src/runtime`. In
  `src/compiler/70.backend/backend/runtime_compiler.spl`, the search upward from the
  executable is skipped on Windows and `SIMPLE_ASSET_ROOT` is not read. It works when
  `SIMPLE_PROJECT_ROOT` points at the runtime source.

- **`simple doc`:** the command is missing from the assembled SDK.

Last seen with the rc.84 compiler. Recheck all three on a newer compiler: they can
still block item 3. The `fmt`, `lint` and `test_runner` failures in the same local run
came from stand-in tools and are not product bugs.

## Item 2: compilers

| Run | Source | Result |
|---|---|---|
| 51472869919 (Windows) | `41e57b90b` | Rungs 2 and 3 failed; rung 4 produced a phase 2 compiler; publish skipped |
| 51697733653 (Windows), 51697737275 (Linux) | `d24877a56` | Rung 1 passed on both; cancelled in rung 2 at 04:41 UTC |
| 51726214357, 51726229897 (manual, release) | `e9e58bf570`, `dec56d15c4` | Waiting for a runner at 15:26 KST; platforms not known |

- The two cancelled `d24877a56` runs came from branch `work/rel100-ci-sdk-20261225` with
  publishing off. That branch is the best lead to the other SDK session.
- The two waiting manual runs use different commits, so they are a matching pair only if
  one run covers both platforms.
- **Starting a pair:** dispatch `phase-ladder.yml` once with `lanes` naming both
  platforms, `commit` set to one sha and `max_rung` 4. `publish` is on by default and
  creates the next RC; with it off, someone must still publish the result.
- **Phase needed:** `assemble-sdk-spk.shs` refuses only seed compilers, so phase 1 is
  accepted. The rc.84 Windows package is phase 1.
- The phase 2 compiler from run 51472869919 starts with only the Windows system folders
  on `PATH`, and so do the programs it builds. Its `native-build` still needs llvm-mingw
  on `PATH` and `SIMPLE_PROJECT_ROOT` set to the runtime source. It refuses projects without `src/`. `fc73c018b6e` fixes
  that, so use a compiler built from a later commit.
- The rc.84 Windows compiler is phase 1 and needs `libunwind.dll` beside it.
  #20565 now ships the DLL in the compiler package.
- **Time:** that Windows run took about 21 hours for four rungs, up to 5.7 hours each,
  including waits. If rung 2 passes, expect about 8 hours.
- **Main risk is cancellation.** Every push to `release/1.0.0` starts a ladder, and
  nearly all recent push-started ones were cancelled. Keep one Linux and Windows pair,
  from the same commit, running to the end.

## Item 3: SDK release

- No `sdk-release.yml` run has started since 2026-12-23. The last three were cancelled
  or failed after 1 to 4.5 hours.
- After publishing, install on Windows with a real `spm.exe` and no platform option,
  start the compiler with only the Windows system folders on `PATH`, build and run a
  small program, and check the Simply page link.

## Parked work

- **SMF:** broken on all platforms; the bug records landed in #20506. Making the writer
  refuse is deferred, because three checks need `compile --format=smf` to exit 0.
- **Windows stage 2 resume:** unproven and parked; nothing committed.
- **`libunwind` static link:** dropped in favour of #20565. Local commit `42c67f28da6`
  in `C:/dev/keep/wt-win-unwind` is kept but must not be landed.
- **GPU fixes:** finished as far as this host allows.

Detailed notes are on the Windows host in `C:/dev/keep/plans/`: `lane-notes-sdk-path.md`,
`lane-notes-smf-coff.md`, `lane-notes-stage2.md` and `release-1.0.0-lanes.md`.
