# `check-host-shs-standalone-copy.shs`: three low review notes

- **Status:** CLOSED (2026-12-08 ARM64: resolved all 4 notes in `scripts/check/check-host-shs-standalone-copy.shs` — Python `shutil.copy*` list/variable loops, guarded `[ -r/-f ... host.shs ]` symmetry across copier and heredoc scans, command-position `cp`/`install` filtering + `for` variable usage check, and `.github/workflows/*.yml` `sparse-checkout` vs `host.shs` cross-check; `--selftest` 14 scans / 39 fixtures PASS and repo scan PASS with 3426 copier lines, 0 standalone copies).
- **Date:** 2026-12-05
- **Severity:** Low — none produces a false PASS on the current tree
- **Found by:** Fable re-review of PR #14278 (merged `9b319b87cd8`, head `0ba7f9905b7`)

1. **Python list-held paths are not detected.** The copier side flags `shutil.copy*`
   lines that name the script, but a `.py` test that builds a list of paths and
   copies them in a loop (`for p in FILES: shutil.copyfile(...)`) is missed.
2. **Guarded loaders are handled inconsistently.** The copier side treats a script
   whose loader tests `[ -r/-f ... host.shs ]` first as not-migrated, while the
   heredoc side masks only a real `. .../host.shs` line or a per-helper
   definition / `command -v` guard. Pick one rule for both sides.
3. **`install` inflates the checked count.** `install` matches prose and package
   commands (`npm install ...`), so these lines are counted as copier lines. That
   only affects the reported count, not the verdict, because a hit also needs a
   migrated basename plus `scripts/`.
4. **Sparse-checkout workflow lists are not cross-checked against host.shs
   sourcing.** A `.github/workflows/*.yml` job whose `sparse-checkout:` list omits
   `scripts/lib` but runs a script that sources `scripts/lib/host.shs` aborts under
   `set -eu` on CI. Missed by the gate on #14305
   (`runtime-file-copy-mode.yml`, fixed there). Severity: medium (CI break, not a
   false PASS of a local copy).
