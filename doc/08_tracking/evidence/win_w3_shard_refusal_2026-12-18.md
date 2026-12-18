# Win W3-3 BugDB Shard Refusal Evidence (2026-12-18)

**Lane:** W3-3 (`Win W3-3 BugDB Shard Refusal`)
**Host:** Windows x86_64 (Git Bash / MSYS2)
**Base branch / SHA:** `origin/release/1.0.0` at `b8fc4f00fcc`
**Work branch:** `work/rel100-w3-shard-refusal-20261218`
**Assigned TODO:** `1470` (`scripts/check/bug-db-shard.shs` multi-platform Windows + BSD shard comparison refusal)
**Status:** `1470: PARTIAL_WINDOWS_PASS_BSD_REMAINING` (`closable: NO` — Windows x86_64 verified PASS; `freebsd` scope selector remains open)

---

## 1. Windows Defects Found & Fixed

1. **`scripts/check/bug-db-shard.shs`**
   - **`rows_of()` / `cmd_changed()` directory fail-open:** Passing a directory to `cmd_changed` caused MSYS2 `gawk` to emit a warning (`is a directory: skipped`) and exit `0` with empty rows, treating the directory as an empty bug DB and emitting the other file's rows as changed with exit `0`. Fixed by requiring `[ -f "$1" ] && [ -r "$1" ]` in `rows_of()` and both inputs in `cmd_changed()`.
   - **`cmd_check()` Windows backslash path mangling:** Passing `$_legacy` via `awk -v legacy="$_legacy"` caused `awk` to interpret backslashes in Windows paths (`C:\Users\...`) as escape sequences (`\U`, `\o`, `\A`, `\L`, `\T`) and abort with `ERROR — cannot read shard inventory`. Fixed by passing `SHARD_MANIFEST`, `SHARD_HASHES`, `SHARD_CSMS`, `SHARD_LEGACY`, and `SHARD_ALG` via `ENVIRON[...]` and stripping both `/` and `\` in basename extraction (`sub(/.*\//, "", s); sub(/.*\\/, "", s)`).
   - **`cmd_check()` spaces in shard paths:** Unquoted `$_list` expansion split shard paths containing spaces before `csm_hash_batch`. Fixed with newline-only `IFS` + `set -f` + `set -- $_list`.
   - **`shard_files()` / `cmd_check()` decoy and hash-count hardening:** Rejected non-regular `*.sdn` entries inside `db/` (`find "$_d" -maxdepth 1 -name '*.sdn' ! -type f`), restricted `.csm` discovery to `-type f`, rejected extra trailing lines in `$_hashes`, and normalized trailing `\r` across awk readers (`AWK_ROWID`, `cmd_merged`, `cmd_extract`, `rows_of`, `cmd_count`, `cmd_check`).
   - **`cmd_extract()` unreadable-file guard:** Added `[ -r "$_src" ]` check before printing `strings |id, value|` and checked `awk` exit status.

2. **`scripts/check/sdn-seal-lib.shs`**
   - **`crc32` unreadable-file fail-open in `csm_hash_batch()`:** Added `[ -f "$_bf" ] && [ -r "$_bf" ] || return 1` so an unreadable/missing file fails closed instead of running `gzip -c -n` on empty stdin and returning `00000000`.
   - **`_chunk_simple()` path-space safety:** Replaced unquoted `$(for ...)` expansion with newline-only `IFS` + `set -f`.

3. **`scripts/check/sync-tracking-db-status.shs` & `scripts/check/bug-claim.shs`**
   - **`db` non-directory fallback fail-open:** Both `merged_bugdb()` (`sync-tracking-db-status.shs`) and `init_db()` (`bug-claim.shs`) previously checked `if [ -d ".../db" ]` and silently fell back to legacy single-file mode when `db` existed as a regular file or broken symlink, allowing mutations to frozen `bug_db.sdn` (and `todo_db.sdn` in sync). Fixed both to fail closed when `db` exists (`-e` or `-L`) and is not a directory.

---

## 2. Regression Test Added

- `test/01_unit/scripts/bug_db_shard_windows_refusal_test.shs` (`30 passed, 0 failed`):
  - **Failed shard discovery:** `db` as regular file, decoy `db/decoy.sdn/` directory, decoy `.csm/` directory, directory input to `changed`/`extract`, missing input to `merged`, partial `find` shim failure (`rc=7` after emitting a shard path).
  - **Partial compare refusal:** `comm`/`sort`/`awk` shims emitting partial lines + `rc=7` in `cmd_changed`, multi-shard `check` where shard 1 is valid and shard 2 has `stale-seal`, `xxhsum` shims emitting short or extra digest lines, end-to-end `bug-claim.shs` refusal (partial `comm`, failing `find`, `db` as regular file) with zero mutations, and end-to-end `sync-tracking-db-status.shs` refusal (malformed `db` file) with zero mutations.
  - **Windows path & CRLF edge cases:** spaces in paths, `cygpath -w` backslash paths and `cygpath -m` mixed paths under `MSYS_NO_PATHCONV=1` on `check` and `count`, and CRLF (`\r\n`) shards/legacy DBs across `check` and `changed`.

---

## 3. Verification Runs on Windows x86_64

| Check | Result | Output |
|---|---|---|
| `sh test/01_unit/scripts/bug_db_shard_windows_refusal_test.shs` | PASS | `bug_db_shard_windows_refusal_test: PASS (30 passed, 0 failed)` |
| `sh scripts/check/bug-db-shard.shs --selftest` | PASS | `selftest-count: PASS ...`, `selftest: PASS` |
| `sh scripts/check/bug-claim.shs --selftest` | PASS | `PASS — bug-claim selftest verified` |
| `sh scripts/check/sync-tracking-db-status.shs --selftest` | PASS | `selftest: fixtures passed`, `PASS — selftest only` |
| `sh scripts/check/check-guard-wiring.shs` | PASS | `check-guard-wiring: PASS — 2233 guard(s) checked, 1104 invoked, 1104 orphaned (549 baselined as known unwired debt, rest justified), 0 NEW unwired, 0 copied hook(s)` |
| `sh -n` on all 5 modified/added `.shs` files | PASS | Exit `0` |
| `sh scripts/check/bug-db-shard.shs check` | PASS | `PASS — 3041 shard(s) checked, 0 offenders (merged view has no duplicate bug id)` |

### Artifact Digests (SHA-256)
- `scripts/check/bug-db-shard.shs`: `2fcd3c37396f633498d4c74e0ef27c432cd09fc8f5df9779a134bd37e9ac9b3c`
- `scripts/check/sdn-seal-lib.shs`: `25d9cd683107a7c4a4e5def262f439787ae0abad1f5e56d32664ac3e95e76542`
- `scripts/check/bug-claim.shs`: `cfce9456e8560366bd1ed39c042db3d304bbde9ff92d6e4a2fa3146bcffd600`
- `scripts/check/sync-tracking-db-status.shs`: `e22233ac83d3f5ecd33e4bde39f6b786f1a33fffeb3e2808c8b67c7cd79dde44`
- `test/01_unit/scripts/bug_db_shard_windows_refusal_test.shs`: `4e364ecadacf3e5e78c14a2e8f6314b0d185164fd62eed5e5e1c6b95fe4d145c`

---

## 4. Tracking v2 §9 Closure Assessment for TODO `1470`

- **Closable:** `NO` (`PARTIAL_WINDOWS_PASS_BSD_REMAINING`)
- **Why remaining open:**
  - `todo_classification`: `applicability = multi_platform`, `confidence = reviewed`
  - `todo_scope_selectors`: `1470, primary, host_os, windows` **and** `1470, primary, host_os, freebsd`
  - `todo_blockers`: `blk_todo1470_win_bsd_shard_refusal` (requires multi-platform Windows and BSD shard refusal verification)
- **Remaining scope:** Run and record the FreeBSD (`freebsd`) shard comparison refusal verification receipt before resolving `blk_todo1470_win_bsd_shard_refusal` and closing `1470`.
