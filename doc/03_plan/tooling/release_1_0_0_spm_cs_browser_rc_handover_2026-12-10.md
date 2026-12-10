# release/1.0.0 handover: spm, cs (Caret Suite), Simple Browser, RC status (2026-12-10)

Handover from the session of 2026-12-09/10 that worked the goal:

1. `spm` downloads Simple tools and libs through GitHub; check the feature and fix it.
2. Simple binary build and feature checks, especially `cs` (Caret Suite).
3. Full-OS Simple (compiler) RC release and tools RC release.

**The goal is not met.** Parts of it landed; the rest is blocked on one thing:
there is no compiler RC newer than `rc-1.0.0-rc.76`. This file records what is
verified, what is not, and what the next session should do first.

All facts below were observed on a Windows 11 x86_64 host against
`ormastes/simple`, branch `release/1.0.0`. Nothing here was verified on Linux,
macOS or FreeBSD hosts.

## 1. Merged into release/1.0.0

| PR | Title | Area |
|----|-------|------|
| #15703 | fix(pkg-tools): extract GitHub tool archives on Windows with the system tar | spm |
| #15709 | fix(spm): keep manifests intact, list Git/path deps, gate prerelease Git tags | spm |
| #15710 | fix(release-tools): shard the tools RC build, keep receipts on kill, fix Windows tar paths | tools RC |
| #15722 | fix(browser): start again, headless --page reads, downloadable simple_browser tool | browser |
| #15734 | fix(browser): make the GUI window browsable (history, forms, live document, scroll) | browser |
| #15737 | fix(cs): honest /close, /reap, /max replies; worktree launch cleanup; Windows HOME fallback | cs |
| #15776 | docs(spm): rename stale snpm references to spm in living docs | spm docs |
| #15807 | fix(check): unbreak required gates on release/1.0.0 (stale baseline rows, host constructs) | gates |
| #15820 | chore(check): prune stale private_import_baseline rows on release/1.0.0 | gates |
| #15801 | fix(browser): two wrong field reads in the session runtime; record open large-page defects | browser |
| #15836 | docs(bug): minimal reproduction for the browser memory runaway | browser |
| #15838 | fix(metal): export metal_sffi_u32_checksum_raw (browser render fails to load on the release tip) | browser |
| #15839 | docs(bug): narrow the browser control-label Arabic runaway | browser |
| #15841 | docs(bug): browser runaway needs the app document path, not the renderer alone | browser |

Notes on what these do and do not prove:

- **#15776** renamed stale `snpm` pointers in five living docs. Dated evidence
  sections were deliberately left untouched.
- **#15807 / #15820** fixed the *base* side of the required check
  "Code Idiom & Structural Ratchet Gates" (stale `private_import_baseline.txt`
  rows; `sed -i` replaced by `host_sed_inplace`; `host_sha256_file` now hashes
  stdin). Without them no PR on the release line could go green.
- **#15838** is a one-word visibility fix (`fn` -> `pub fn` at
  `src/lib/nogc_sync_mut/io/metal_sffi.spl`), a regression from `96d21cd1011`
  that broke every browser render load on the release tip.
- **#15737 (cs)** was checked under the interpreted Rust seed only. **A native
  `cs.exe` was never built** (see section 3).
- A `font_sffi.spl` change (load by path instead of `rt_font_load_array`) was
  tried and **deliberately not landed**: shared loader, exact-bytes guarantee,
  and the defect is seed-only.

## 2. Verified state on 2026-12-10

### spm install from the GitHub tools RC

Run under the rebuilt Rust seed, inside a hard 12 GB Job Object cap:

| Command | Result |
|---------|--------|
| `spm install caret --rc` | **Works.** Downloaded from `tools-1.0.0-rc.76.1`; installed `caret.exe` SHA-256 `7056d766...42d129` matches the `.sha256` sidecar in the archive; archive SHA-256 `a0473471...1872da`. Peak 0.38 GB. |
| `spm install cs --rc` | **Fails (expected):** `Requested tool 'cs' is not in release archive 'simple-tools-1.0.0-rc.76.1-windows-x86_64-msvc.tar.gz'; this release does not ship it`. |
| `spm install svim --rc` | Fails the same way: not in the archive. |

The archive `simple-tools-1.0.0-rc.76.1-windows-x86_64-msvc.tar.gz` contains
`caret`, `cmm_lsp`, `devhub`, `serial_mcp`, `simple_lsp_mcp_server`,
`simple_mcp_server`, `simple_test_runner`, `sj`, `t32_cli`, `t32_lsp_mcp`
(list may be longer; only the first 20 entries were read). It does **not**
contain `cs`, `simple_browser`, `svim`, or any libs.

Install location on Windows: `%APPDATA%\simple\tools\bin\` with receipt
`tools-install.sdn`. Redirecting `HOME`/`USERPROFILE` does **not** redirect it;
a test install lands in the real profile.

**Not verified:** downloading *libs* through spm from any GitHub release. No
published release carries them.

### Releases

- Latest compiler RC: `rc-1.0.0-rc.76` (2026-12-06).
- Tools RCs: `tools-1.0.0-rc.76`, `tools-1.0.0-rc.76.1` — **Windows MSVC only**.
  In the manifest every other platform has `tools_archive: none`.
- Last `platform-wide-tools-rc.yml` run: failed 2026-12-08.

### Phase ladder (compiler RC)

- `phase-ladder.yml` has `cancel-in-progress: false`, and its concurrency group
  is per branch. A new push replaces the previous **pending** run, so
  push-triggered runs on `release/1.0.0` keep ending as cancelled under a busy
  landing queue.
- A manual dispatch that names specific lanes gets its own group suffix, so by
  the concurrency expression pushes should not displace it. This was read from
  the workflow file, **not observed**: one such run sat `queued` for two days
  (below), so do not assume a named-lane dispatch simply runs.
- All-lane run `47827212713`: 25 failed jobs.
  - linux-x86_64 rung 1: `phase-ladder: Linux build timeout, exit=124`. Source
    load and HIR finished (~254 s); the MIR phase had 1,885 modules remaining
    when the budget ran out. Not a compile error.
  - Windows MSVC rung 4: `rss-measurement-failed` (exit 89), after a
    bootstrap-compiler release download failed. CI infrastructure.
- Manual runs of 2026-12-07: `47891277631` (linux-x86_64) failed on all four
  rungs; `47919280940` (windows-x86_64) failed at rung 1; `47922972804` was a
  `startup_failure`; `47900318993` was still `queued` on 2026-12-09;
  `47907786998` is marked success but was FreeBSD-only, all four rungs failed inside it and
  `publish` was skipped — it produced no RC.

## 3. Unfinished items and blockers

| # | Item | Blocker |
|---|------|---------|
| 1 | `spm install cs --rc` from GitHub | No release ships `cs`. Needs a tools RC built from a compiler that can build `cs`. |
| 2 | spm download of libs | No release ships libs. Same dependency. |
| 3 | Native `cs.exe` build | The rc.76 compiler fails in MIR lowering ("MIR shard aggregate failure"). Needs a newer compiler RC. |
| 4 | Full-OS compiler RC | Phase ladder not green: linux MIR-phase timeout, Windows RSS-measurement step. |
| 5 | Full-OS tools RC | Depends on 4. Owner decision earlier in the session: wait for a new compiler RC. |
| 6 | Browser large-page memory runaway | Cause not located. See below. |
| 7 | Tracked `bin/simple.exe` is stale | Do not commit a replacement seed binary (`.claude/rules/bootstrap.md`). |

Items 1, 2, 3 and 5 all unblock from item 4.

### Browser memory runaway (item 6)

Bug record: `doc/08_tracking/bug/browser_large_page_gui_exit_and_commit_exhaustion_2026-12-09.md`.

- Open 1: under the seed, `rt_font_load_array` returns a non-handle.
- Open 2: GUI exits 1 with `array index out of bounds: index is 0 but length is 0`.
- Open 3: memory runaway, ~1.5 GB/s. Minimal page:
  `<select id="s"><option value="ar">العربية</option></select>`; also
  `<button>العربية</button>`. It is a form-control label with Arabic text, not
  select-specific and not the font handle.
- The direct render entries (`simple_web_layout_render_html_pixels`,
  `browser_render_html_frame_at_scroll`) do **not** reproduce it. It needs the
  app document path: `browser_engine_frame_at(url)` ->
  `browser_page_document_html(url)`. A direct probe of that path panics with
  `match expression exhausted ... match at line 17` before reaching the runaway.
- Even a healthy home-page render peaks near 9 GB commit under the interpreted
  seed.

A real fix has two parts: find the unbounded growth on the document path, and
give the browser a memory ceiling of its own so a pathological page fails the
page rather than the host.

## 4. Host safety rule (mandatory on this Windows host)

On 2026-12-09 an **uncapped** headless browser render (`seed.exe`, a
wikipedia.org page) reached 76 GiB private commit, crashed `dwm.exe` and other
sessions, and ended in a hard freeze and reset.

- Never run `seed.exe`, a browser render, or a runaway probe without a **hard
  Job Object memory limit of 16 GB or less**. A polling watchdog that kills
  above a threshold is not enough.
- Run at most **one** child build/test process at a time.

Recipe: create the process suspended, assign it to a Job Object with
`JOB_OBJECT_LIMIT_JOB_MEMORY` (`0x200`) plus `KILL_ON_JOB_CLOSE` (`0x2000`) via
`SetInformationJobObject` class 9, then resume the thread. A PowerShell
P/Invoke wrapper built this way was checked with a 4 GB allocation under a 1 GB
limit: allocations failed with OutOfMemory and the job peaked at 1.05 GB. The
wrapper is not in the repo. It was at
`C:\Users\ormas\AppData\Local\Temp\claude\s\098011189985\scratchpad\jobrun.ps1`
(a temp directory that may be cleared; recreate it from this recipe). If it is needed again, it belongs under `scripts/` as a
`.shs`/`.spl` helper rather than a private script.

## 5. Next session: do this, in order

1. **Read state (no builds):**

   ```bash
   gh release list --limit 5
   gh run list --workflow=phase-ladder.yml --limit 6
   gh run list --workflow=platform-wide-tools-rc.yml --limit 3
   ```

   If a compiler RC newer than `rc-1.0.0-rc.76` exists, go to step 3.

2. **Get a compiler RC.** This is the single blocker. Publication needs the
   owner's approval; on 2026-12-10 the owner answered "do not dispatch" for a
   manual phase-ladder run from that session. The work is:
   - linux-x86_64 rung 1: make the MIR phase fit the lane time budget or raise
     the budget (`.github/workflows/phase-ladder.yml`; log line
     `phase-ladder: Linux build timeout, exit=124`).
   - Windows MSVC rung 4: fix the `rss-measurement-failed` step and the
     bootstrap-compiler release download it depends on.
   - Then, with approval, dispatch a manual run naming the lanes so pushes do
     not displace it. Inputs: `lanes`, `build_jobs`, `max_rung`.

3. **Tools RC.** Once a compiler RC exists, run `platform-wide-tools-rc.yml`
   for all platforms (approval needed: it publishes). Confirm the archive
   contains `cs`, `simple_browser` and the libs:

   ```bash
   gh release view <tools-tag> --json assets --jq '.assets[].name'
   gh release download <tools-tag> -p 'simple-tools-*.tar.gz' -D <empty dir>
   tar -tzf <archive>
   ```

4. **Verify spm against it** (inside the memory cap, one process at a time):

   ```bash
   <simple> src/app/spm/main.spl install cs --rc
   <simple> src/app/spm/main.spl install caret --rc
   ```

   Expect `Installed 1 Simple tools binaries from ormastes/simple@<tag>` and a
   SHA-256 that matches the archive's `.sha256` sidecar. Accepted tool names
   are listed in `src/app/pkg/tools_gh.spl`. Then run the installed `cs` and
   check the replies changed by #15737 (`/close`, `/reap`, `/max`).

5. **Browser runaway.** Start from the bug record and the minimal page above,
   on the app document path. Spec that passed 4/4 after the fixes:
   `test/01_unit/app/browser/browser_shell_page_interaction_spec.spl`. A seed
   built with debug symbols would give a native stack; the current one has no
   PDB. On 2026-12-10 the owner chose to leave this recorded rather than
   continue probing.

## 6. Landing notes for release/1.0.0

- PR-only, from a `work/<topic>` branch based on `origin/release/1.0.0`.
- Run `gh pr edit <n> --body-file <file>` once after opening, to fire the
  admission check.
- The required check is "Code Idiom & Structural Ratchet Gates". It runs the
  **base's** `scripts/check`, so a base-side failure must be fixed by its own
  PR first.
- A green PR is often refused as `BEHIND`; `gh pr update-branch <n>` and wait
  again, or the owner lands it with `gh pr merge <n> --admin --merge` after a
  real review (`.claude/rules/vcs.md`).
- Never touch existing tags. Never commit a new seed binary.
