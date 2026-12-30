# Windows SDK handover (2026-12-25, updated 2026-12-26)

Goal: the Simple SDK for Windows can be downloaded through `spm` and the Simply page.

**State at 13:44 KST on 2026-12-26:** not reached. No Windows SDK is published. The SDK
script fixes and the two ladder fixes (#20910) have landed. Phase 1 passed on Linux and
Windows in ladder run 51855880082 and was published as `rc-1.0.0-rc.86`; the Windows
phase-1 compiler built and ran a `std` program (TODO 1597). The tools release, SDK release
and download test remain separate work.

**Time left (estimate):** about 15 to 30 hours if nothing fails, most of it GitHub queue and
build time. Basis: the last two completed tools runs took 14 and 19 hours from dispatch to
end (one shorter run took 7); two `sdk-release.yml` runs took 3 to 5 hours, but both failed
at the package step, so a full run can take longer, and two runs are needed. Each failed
gate adds a fix, a review and at least one more run.

## Remaining work, in order

| # | Item | State | Next action |
|---|---|---|---|
| 1 | SDK package and qualification fixes | **Landed**: #20774, #20824 | None |
| 2 | Linux and Windows compilers from one commit | **Complete**: `rc-1.0.0-rc.86` published from 4c7b648b53d1; Windows `std` native-build/run passed (TODO 1597) | Use the same commit and RC in items 3 and 4; this does not mark the SDK released |
| 3 | New tools release | Not started | Dispatch `platform-wide-tools-rc.yml` as in item 3, when no other run waits (TODO 1596) |
| 4 | SDK release | Blocked by 2 and 3 | Dispatch `sdk-release.yml` |
| 5 | Download test on Windows | Blocked by 4 | See item 5 below |
| 6 | Second review of the README and logo changes (#18849, #18906) | Complete | Logo and rendered page reviewed 2026-12-26; no findings (TODO 1599) |

## Owner decisions (2026-12-25)

- **SDK version:** `1.0.0-rc.2`, Linux and Windows together, from one commit.
- **Who builds:** the session that wrote this update. It leaves the other session's
  ladder runs (51726214357, 51726229897) alone.
- **Decided 2026-12-24:** the first Windows SDK may ship without SMF support.

## Item 1: what landed

- `assemble-sdk-spk.shs` ships `libunwind.dll` beside Windows executables that import it,
  and refuses the package when the DLL is missing.
- `qualify-sdk-install.shs` gate 3 hashes the environment a native Windows program sees and
  writes native paths into the runner manifest.
- `cross-compile-platform-tools.shs` builds the Windows `simple_build_runner` from
  `windows_main.spl`. The portable entry refuses every explicit root on Windows.
- `native-build` finds the C runtime of the installed package through `SIMPLE_ASSET_ROOT`,
  after the walk from the running executable (#20824).

**Lost commits.** `649719f0efb`, `9274476c1a6` and the notes in `C:/dev/keep` are not on the
Windows host this update was written on, and the first two are not on GitHub. The DLL part
was written again. The rest (`spm` install, downloads manifest writer, `sdk-release.yml`,
its bug records) was not. The basic path works without it: on Windows the published
`spm.exe` (tools-rc.82) found `sdk-1.0.0-rc.1`, chose `windows-x86_64` by itself, refused it
because no such package exists, and installed the Linux package with a receipt. Bring the
commits back only if a later step shows that they are needed.

**Checked on Windows**

- The self-tests of all three scripts pass (`qualify-sdk-install.shs` uses mock programs).
- `spm_sdk_install`, `spm_sdk_fetch_all`, `tools_gh`, `sdk_downloads_manifest` and
  `sdk_platform_plan` pass.
- `runtime_compiler_spec`: 21 of 26 pass. The same 5 fail without the change.
- With only the Windows folders on `PATH`, the rc.84 compiler starts when the DLL is beside
  it and does not start without it.

**Not proven**

- **No real SDK has passed the whole qualification on Windows.** Expect the first
  `sdk-release.yml` run to find more in gate 3 or 4. The gates stop the release then.
- The Windows runner entry has not run as a built program from this catalog. A local build of
  it with the rc.84 compiler ran out of memory at a cap of 16 GiB.
- The new runtime lookup has not run in a built compiler.
- A program that uses `std` failed in `native-build` with the rc.84 Windows compiler
  (`visibility-manifest-source-binding-invalid`). The rc.86 Windows phase-1 compiler now
  builds and runs it: receipt `rcpt_win_s1_1597_rc86_20261226` records PASS 9/9,
  `main_std.exe` printing `std ok`, exit 0, 3.24 seconds and 57 MiB RSS. TODO 1597 is
  closed on that exact build/run criterion without a native rerun. The linked bug
  `released_compiler_unusable_in_user_git_project_2026-12-23` remains open pending SDK
  publication; this compiler-package check is not an SDK release or installation test.
- `simple doc`: `simple_doc` is still not in the tools catalog. Gate 1 also accepts
  `doc-coverage --help`, and `simple_doc_coverage` is a required SDK tool, so this should not stop
  the release. Not tested with the real tools.
- The standalone `spm` MSI holds only `spm.exe`. The tools-rc.82 `spm.exe` does not import the
  DLL; if a later one does, that MSI will not start.
- The gate environment must have `OS=Windows_NT`. Record:
  `windows_host_os_depends_on_os_env_variable_2026-12-25`.

## Item 2: compilers

- **Run 51820843056 gives no Windows compiler.** Its pin was
  `14d217f529efe77adc41e553675e7333b6280c1d`.
  - Windows, rungs 1 to 4: `actions/checkout` stopped with `Filename too long`. The fixture
    `test/fixtures/compiler/long_module_name` had a path of 267 characters. It is now 182, and
    the escaped module name is still over 255 bytes, which is what the fixture is for. Every
    Windows workflow with a full checkout of an older pin has the same problem.
  - Linux, rungs 2 to 4: the phase 1 compiler refused `_pp_parse_combinator`. Record:
    `statement_if_branches_with_text_and_bool_refused_2026-12-26`. Rung 1 passed. The function was
    rewritten; that Linux rung 2 now runs to the end is not proven.
- **Current run:** 51855880082, `lanes=linux-x86_64,windows-x86_64`, `fresh=true`, `publish=true`,
  `max_rung=1`, `commit=4c7b648b53d18a2c19e631a76b28204191ebf08c` (the merge of #20910). The
  Windows checkout works; rung 1 took 46 minutes on Windows and 47 on Linux. Use that same
  commit in items 3 and 4. Any pin before it fails on Windows. GitHub shows the branch head as
  the head of the run, not this commit. The run has its own queue, so pushes to
  `release/1.0.0` do not replace it.
- **Phase needed:** the assembler refuses only seed compilers, so phase 1 is enough. A failed
  later rung does not by itself block the SDK, as long as both platforms are published from
  this commit.
- **Why `max_rung=1`:** in both runs of the other session (Windows 51726214357, Linux
  51726229897) rung 2 reached its time limit (exit 124), and Windows rungs 2 and 3 failed in
  51472869919. A Windows run of four rungs took about 21 hours. Higher rungs add risk and
  time, not a package that the SDK needs.
- `rc-1.0.0-rc.85` has no Windows package, so it is not a pair.
- **Published pair and Windows check:** `rc-1.0.0-rc.86` contains the Linux and Windows
  phase-1 SPKs from 4c7b648b53d18a2c19e631a76b28204191ebf08c. Existing receipt
  `rcpt_win_s1_1597_rc86_20261226` closes TODO 1597 with PASS 9/9 on Windows x86_64:
  `main_std.exe` printed `std ok`, exited 0 in 3.24 seconds and used 57 MiB RSS. This is
  compiler-package evidence only; no SDK publication is claimed.

## Item 3: tools release

The published tools (rc.84 and older) hold the Windows runner built from the portable entry,
so gate 3 is expected to fail with them. Dispatch `platform-wide-tools-rc.yml` with `publish=true`,
`commit=` the commit of item 2 and `simple_rc_tag` set to the RC of item 2. Set both:
an empty `commit` builds from the commit of `simple_rc_tag`, and an empty `simple_rc_tag` means the
newest RC, so the tools could ship the portable runner again.
That workflow keeps one waiting run only: a new dispatch cancels the one that waits, so look
first. None was waiting or running at 09:40 KST on 2026-12-26.

## Items 4 and 5: SDK release and download test

- Dispatch `sdk-release.yml` with the platforms `linux-x86_64,windows-x86_64`, the RC of
  item 2, the tools release of item 3, `release_tag` `sdk-1.0.0-rc.2` and the same `commit` (empty
  means the head of the branch). Every receipt in a release must share one source revision. `publish` is off by
  default. Run it once with `publish` off, then with `publish` and `advance_index` on, so that
  `spm` finds the new release.
- Then on Windows: install with a real `spm.exe` and no platform option, start the compiler
  with only the Windows system folders on `PATH`, build and run a small program and one that
  uses `std`, and check the Simply page link.
- The compiler starts with only the Windows folders on `PATH`, but `native-build` still needed
  llvm-mingw on `PATH` when last tested. Add it for the build step, and say so in the result.

## Item 6: README and logo

The README changes were read again and every local link in them exists. On 2026-12-26,
the second review inspected `assets/brand/simple-iceman.svg` directly and used Playwright
Chromium to view both the standalone SVG and the rendered `release/1.0.0#readme` page.
The logo is intact and legible; the centered logo, title, tagline, four-badge row, links,
and Quick Start content render without clipping, overlap, or broken-image placeholders.
No P0/P1 or other review findings remain.

## Parked work

- **SMF:** broken on all platforms; the bug records landed in #20506. Making the writer
  refuse is deferred, because three checks need `compile --format=smf` to exit 0.
- **Windows stage 2 resume:** unproven and parked; nothing committed.
- **`libunwind` static link:** dropped in favour of #20565.
- **`windows-aarch64`:** not covered by the DLL step, and its qualification on Linux stops at
  gate 3 without a gate result.
