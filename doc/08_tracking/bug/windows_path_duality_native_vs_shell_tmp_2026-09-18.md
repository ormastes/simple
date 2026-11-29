# Windows path duality: native file APIs, raw rt_ externs, and the POSIX shell see three different files for /tmp paths

- **Filed:** 2026-09-18
- **Status:** OPEN — architectural debt; per-spec workarounds only until the
  boundary is made total.

## The three namespaces (measured on a Git-Bash Windows host)

1. `host_path_native("/tmp/x")` -> `<drive>:\tmp\x` (used by the file_ops
   wrappers that route through the boundary).
2. Raw `rt_file_*` externs called WITHOUT the boundary (e.g. the historical
   `rt_file_publish_noreplace(staged, destination)` in `file_publish_noreplace_raw`)
   receive the canonical `/tmp/x` verbatim; the Windows API resolves that
   against the current drive root.
3. `shell()` commands (Git Bash) resolve `/tmp` to the MSYS-internal temp,
   which on the measured host is NEITHER `<drive>:\tmp` NOR `%TEMP%`.

A spec that writes through one namespace and reads through another therefore
sees two different files. The `duplicate_check/cache_spec` invalidation test
pinned this: the cache hashes natively (boundary) while its fixture tokenizer
read via `shell cat` — tokens never changed, and the test failed on Windows
only. Fixed 2026-09-18 by making the spec read natively
(`file_read_text`), which is self-consistent on every platform.

## Attempted and reverted

Mapping `/tmp` -> `%TEMP%` inside `host_path_native_for` was tried and
reverted the same day: several raw rt_ call sites bypass the boundary
entirely (write and hash land in different namespaces anyway), so a partial
mapping made write-vs-hash WORSE (hashes started returning "" for files the
raw writes placed in `<drive>:\tmp`).

**Correction 2026-09-19:** the mount table on the Git-Bash host maps `/tmp`
to `%TEMP%` (`usertemp` mount) — the shell and %TEMP% agree. The real split
is exactly TWO namespaces: the native boundary (`<drive>:\tmp` for unmapped
POSIX paths) vs everything routed/MSYS-aware (%TEMP%). The reverted mapping
would have aligned the boundary with %TEMP%; it stays reverted only because
raw bypasses (since fixed for publish; `rt_file_write_text` in io_runtime
line 230 was verified to map) must be audited first.

## What would fix it properly

- Route EVERY path-taking rt_file call through `host_path_native`
  (`host_path_boundary_spec` now pins this; `file_publish_noreplace_raw` was
  the last known bypass, fixed 2026-09-18).
- Decide and document ONE /tmp convention for the Windows lane (either the
  native boundary maps /tmp -> %TEMP% AND all raw call sites are eliminated,
  or specs use a repo-local fixture dir and never /tmp).
- Until then, specs must read and write through the SAME layer (native
  file_ops or shell, not both).

## Related triage notes (2026-09-19, whole-suite run)

- ui.chromium text_metrics family (13/14 fail, "expected 0 to be greater
  than 0"): FontRenderer.browser_serif_default() finds no loadable font.
  The seed DOES export spl_fonts_call_init_blob/init_path/layout_text, so
  the SFFI backend exists; the failure is candidate-path resolution. The
  spec imports browser_serif_font_candidates from common.text_layout
  (a THIRD provider copy beside the nogc_sync_mut and gc_async_mut ones) —
  check that copy's candidates include the bundled
  assets/fonts/google-fonts paths and Windows C:/Windows/Faces before
  touching the loader. Serif candidates also lack the
  browser_platform_sans_faces()-style Windows hook that sans has.


## 2026-11-13 triage (lane p3-io, work/p3-io-20261113)

Still OPEN — architectural, unchanged. This lane's scripts_reorg_left repoints
(test/specs reading and writing through the SAME layer, new `scripts/{check,os,
qemu,rtl,fpga,setup}/` paths verified on disk before edit) are consistent with
this record's interim rule ("specs must read and write through the same layer")
but do not attempt the boundary totalisation. The merged-pattern work here used
repo-relative fixture paths throughout, avoiding `/tmp` duality. No code change
in this closure; the proper fix remains routing every path-taking rt_file call
through `host_path_native` and adopting ONE /tmp convention for the Windows lane.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur: architectural boundary debt unchanged. This lane followed the record's
interim rule (specs read and write through the same layer; repo-relative
fixture paths, no `/tmp`). The proper fix — routing every path-taking rt_file
call through `host_path_native` and adopting ONE /tmp convention for the
Windows lane — remains open. No in-lane change.


## 2026-11-29 p3we lane — reproduced on Windows, still OPEN (owner decision)

`host_path_native("/tmp/dupprobe.txt")` (seed simple-local-20261127l.exe) returns
`\tmp\dupprobe.txt` (drive-root `C:\tmp`), while Git Bash `/tmp` is `C:/Users/<u>/AppData/Local/Temp`
(%TEMP%). Two namespaces confirmed. Fix needs the owner decision on ONE /tmp convention plus an
audit of all raw rt_file call sites; not changed.

## Owner decision 2026-11-29 and implementation (lane p3-we)

Owner decision 2026-11-29: on Windows, native file APIs / `host_path_native`
map POSIX `/tmp` and `/tmp/...` to the user temp dir `%TEMP%` (falling back to
`%TMP%`), matching Git Bash/MSYS, instead of the drive root `C:\tmp`.

- `src/lib/nogc_sync_mut/fs/host_path.spl`: `host_path_native_for` now routes
  through `host_path_native_windows_tmp(path, temp)` (pure Simple; explicit-temp
  test seam). Segment-exact (`/tmpfoo` untouched), trailing `\` on TEMP not
  doubled, empty TEMP falls back to the old drive-root form, non-Windows stays
  identity.
- Pinning spec: `test/01_unit/lib/nogc_sync_mut/fs/host_path_spec.spl` (green via
  `C:/dev/keep/seeds/simple-local-20261127l.exe test`).
- `scripts/setup/setup.shs` prints a WARNING (never fails) on MINGW/MSYS/CYGWIN
  when %TEMP% is not `C:\tmp` or `D:\tmp`.
- Remaining work (status stays open): raw `rt_file_*` callers that do not use
  `host_path_native` still hand `/tmp/x` to the Win32 API unmapped (resolved
  against the drive root). Audit list (src/lib + src/app files calling
  `rt_file_*` without referencing `host_path_native`, 133 files, a superset:
  many are callers of routed wrappers or non-/tmp paths) follows.
