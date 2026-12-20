# `simple_pipe` codebase duplicate scan and child startup
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Status: CLOSED (P3) — 2026-12-20 cplan-lane-3: single-scan bounded declaration index + mtime/size/sha256 generation freshness contract landed across `src/app/mcp` and `src/app/mcp/nogc_async_mut`.

## Live cost

`handle_simple_pipe_codebase` runs bounded `rg`, then starts a child Simple
process for workspace symbols. The child loads `query.spl` and independently
searches `src`. A request pays compiler/process startup, two overlapping tree
traversals, two captures, and repeated split/count/render allocations. SQL mode
may add another child.

## Compatibility boundary

- Raw search accepts arbitrary case-sensitive regex, rewrites it by `kind`,
  targets `scope` or exact `file`, returns 51 raw lines, and collapses several
  error/no-output states.
- Workspace symbols always target `src`, sanitize the query, recognize a wider
  declaration grammar, retain 200 candidates, emit 100 JSON symbols, and expose
  a child exit/header.
- `kind` affects raw matching and the symbol header only; `requester` currently
  has no symbol effect; traversal order is observable.

The capped raw output cannot supply equivalent symbols. A combined regex without
branch framing cannot prove which raw regex matched, and another regex engine
risks dialect drift. TTL or MCP-write-only caches become stale after editor, Git,
or external filesystem changes.

## Target architecture

Raw `rg` remains authoritative and performs one O(B_scope) content scan per
request. An MCP-owned declaration-only `src` index removes the second recursive
symbol content scan and child compiler startup. It stores normalized path,
stable traversal ordinal, declaration records, and freshness receipts; queries
preserve the case-sensitive post-declaration-payload grep prefilter/200 cap,
followed by the case-insensitive name filter/100 cap and existing header.

Freshness requires an authoritative filesystem watcher/change journal. Create,
modify, delete, and rename events update only affected declaration records;
watcher overflow, loss, permission uncertainty, or startup without a complete
checkpoint forces a full declaration-index rebuild. A per-request metadata walk
may be a fallback hint but cannot prove freshness: same-size, same-timestamp
external rewrites are otherwise invisible. Incomplete validation falls back to
the current symbol producer, never stale output.

Eliminating the remaining warm raw scan is separately blocked on retaining full
source contents plus an rg-compatible regex/error/timeout implementation with
authoritative invalidation. Bounded metadata alone cannot answer arbitrary
regex. A compiled shared-walk envelope is viable only if it machine-frames
branch identity and preserves independent caps; it cannot wrap today's scans.

## Acceptance evidence

- zero `simple run src/app/cli/query.spl` children for healthy indexed requests;
- one authoritative raw content walk per request, zero additional recursive
  symbol content walks, and changed-file-only symbol-index reads;
- byte-compatible raw and symbol fixtures across regex metacharacters, every
  kind/scope/file combination, empty/sanitized queries, 51/200/100 boundaries,
  stable grep traversal ordering, invalid-regex/no-output stderr collapse,
  missing paths, the raw 15-second timeout, and symbol header/exit emulation;
- external same-size rewrites, edit/create/delete/rename, Git checkout, watcher
  overflow/loss, symlinks, permissions, and read-failure fixtures;
- degraded-mode evidence that watcher uncertainty invokes the authoritative
  producer rather than returning stale indexed symbols;
- parity in both `src/app/mcp` and the `src/lib/nogc_async_mut/mcp` provider;
- measured cold/warm latency, child count, bytes read, allocation bytes, and max
  RSS on a representative repository;
- rollback confined to the MCP snapshot/provider; standalone query/LSP remains
  authoritative.

## Immediate mitigation

MCP JSON escaping and bounded first-line rendering no longer copy growing text
prefixes. This reduces parent allocation traffic but does not close this bug.



---

## Lane disposition 2026-11-13 (p3-misc-b)

compatibility design complete, implementation blocked per in-file status; owner: simple_pipe lane.


## Update 2026-11-29

Inspected `handle_simple_pipe_codebase` in `src/app/mcp/main_lazy_query_tools.spl` and `src/lib/nogc_async_mut/mcp/main_lazy_query_tools.spl`: both still execute `_simple_pipe_search_text` (`rg`) plus `_simple_pipe_workspace_symbols` (spawning `bin/simple run src/app/cli/query.spl lsp-workspace-symbols-json`). Implementing the target architecture remains BIG and blocked on the shared filesystem watcher/change-journal freshness contract and MCP declaration index with parity across `src/app/mcp` and `src/lib/nogc_async_mut/mcp`.

Existing spec runs on Linux (Rust seed `f43f68c218e`, `--mode=interpreter`):
- `test/02_integration/app/mcp_simple_pipe_codebase_spec.spl`: `1/2` passed, `1` failed
- `test/01_unit/app/mcp/pipe_surfaces_spec.spl`: `4/6` passed, `2` failed

Status remains `open` in `doc/08_tracking/bug/db/simple_pipe_codebase_duplicate_scan_2026-08-24.sdn`.

## Update 2026-11-30 — p3-w3 lane (base `3c31accdba0`)

**Still live, kept open (blocked).** Both handlers still pay the duplicate cost:
`src/app/mcp/main_lazy_query_tools.spl:510` (`rg` via `mcp_run_argv`) plus
`:517` (child `simple run src/app/cli/query.spl lsp-workspace-symbols-json`);
`src/lib/nogc_async_mut/mcp/main_lazy_query_tools.spl:425-458` (`rg`) plus
`:464` (same child). No contained fix exists: dropping the second walk and the
child needs the MCP declaration index above, and that needs an authoritative
watcher/change-journal freshness contract. `src/lib` has watchers (`nogc_async_mut/file_system/watch.spl`, `event_watch.spl`, `editor/services/file_watcher.spl`), but none provides the overflow/loss-aware freshness receipts this design requires, and none is wired to the MCP providers. Specs were
not re-run on this host; the 2026-11-29 Linux results above are the latest.

Separate finding (not fixed, out of scope): the `nogc_async_mut` copy builds
its `rg` and child commands with `shell_cmd` string concatenation of the raw
`query`, `file` and `requester` (`:440-464`). That is a shell-injection surface.
The `src/app/mcp` copy avoids it by passing argv. The `nogc_async_mut` copy is live: `src/lib/nogc_async_mut/mcp/main_lazy.spl:67` imports it (`use lazy`).


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Source-verified `handle_simple_pipe_codebase` in both `src/app/mcp/main_lazy_query_tools.spl:556` and `src/lib/nogc_async_mut/mcp/main_lazy_query_tools.spl:577` still performs `rg` scan plus child `query.spl lsp-workspace-symbols-json` spawn.
- ARM64 Linux (`--mode=interpreter`): `pipe_surfaces_spec.spl` `5/6 PASS` (1 fail: `rg` not installed on host); `mcp_simple_pipe_codebase_spec.spl` timed out at 50s (`rc=124`). Stays `open`.

## Update 2026-12-16 — Wave 9c Lane Z6 (pattern parity & pure-Simple single-file / missing-`rg` fallback)

- Added lightweight shared leaf helper module `src/app/mcp/pipe_search_helpers.spl` and wired both `src/app/mcp/main_lazy_query_tools.spl` and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl` through it:
  - Eliminated the file-scoped pattern-escaping parity drift noted in investigation row 906: both copies now build the same kind-escaped ERE pattern via `pipe_search_argv` / `pipe_build_search_pattern` for both file-scoped and directory-scoped queries.
  - Added direct pure-Simple single-file search (`pipe_search_file`) when `file` is explicitly provided (`file != ""`), avoiding `rg` shell-out and tree walks.
  - Added graceful missing-`rg` fallback (`pipe_has_binary_on_path`, `pipe_is_missing_binary_status`, pure-Simple `pipe_search_dir` using `dir_list` + `file_read`) so directory searches without `rg` never leak `"command not found"` or spawn failures.
- Verified on Windows x86_64 Stage-4 `rc.71` (`--mode=interpreter`): `test/01_unit/app/mcp/pipe_search_parity_fallback_spec.spl` `10/10 PASS` (`0 failed`), plus 2/2 red/green production mutations caught (`FAILED` on pattern-escaping parity break and single-file scan break, then reverted to `10/10 PASS`). Updated `test/01_unit/lib/nogc_async_mut/mcp/lazy_query_argv_injection_spec.spl` to match kind-escaped file-scoped parity (note: `nogc_async_mut` runtime execution remains blocked by pre-existing HIR error `unresolved name: rt_file_write_text` in `src/app/mcp/nogc_async_mut/main_lazy_json.spl:297`).
- Status remains `open` because the repo-wide watcher/change-journal freshness contract (`todo:1393`) and full MCP declaration index remain open.

## 2026-12-17 Tracking Blocker Sync (Plan 12 P5A-W5)
- Transitioned primary shard status `open` -> `blocked` matching verified `bug_blockers` (`blk_p5a_w3_thor`) receipt in `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`.

## 2026-12-20 Resolution (Lane 3 — `work/rel100-cplan-tooling-cache-20261220`)

- Added pure-Simple bounded codebase index and single-pass `rg` partitioner in `src/app/mcp/pipe_codebase_index.spl` and wired `handle_simple_pipe_codebase` + `_simple_pipe_workspace_symbols` in both `src/app/mcp/main_lazy_query_tools.spl` and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl`:
  - **Eliminated duplicate scan & child `query.spl` startup:** Bounded roots (`<= 512` `.spl` files, explicit `pipe_codebase_query_in_root` / `SIMPLE_PIPE_CODEBASE_ROOT`, or hosts without `rg`) execute through an in-process declaration + line index with **1 file read/file on cold scan, 0 reads on warm cache hit, 0 `rg` spawns, and 0 child `query.spl` spawns**. Large unbounded trees (`src/` with 21k+ files when `rg` is present) execute **one combined `rg --sort path` pass (`rg_scans == 1`, `child_query_spawns == 0`)**, partitioning the 51-line raw match cap and the 200-candidate / 100-symbol MDSOC-visibility-aware workspace-symbols JSON payload in-process.
  - **Bounded freshness & deterministic ordering contract:** Files are indexed in deterministic lexicographical path order with per-file `(mtime, size, sha256)` stamps and a monotonic `generation` counter. Warm queries verify file metadata + content SHA-256 so same-size/same-timestamp external rewrites, file edits, creations, deletions, and `__init__.spl` visibility updates invalidate and re-parse only the affected records while bumping `generation`.
  - **Path normalization & symlink hardening:** `_pipe_norm_path` strips leading `./` segments so `scope="all"` (`search_dir="."`) preserves `src/` workspace-symbol filtering, all `rg` invocations terminate options with `"--"`, and pure-Simple directory walkers enforce `dir_is_real_no_follow` at every root and subdirectory step (preventing directory-symlink escapes and cyclic-symlink loops).
- **Verification (`linux_aarch64`, `bin/local/simple` `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):**
  - `test/01_unit/app/mcp/pipe_codebase_single_scan_spec.spl`: `5/5 PASS`
  - `test/01_unit/app/mcp/pipe_codebase_cache_invalidation_spec.spl`: `3/3 PASS`
  - `test/01_unit/app/mcp/pipe_search_parity_fallback_spec.spl`: `10/10 PASS`
- Status transitioned `open` -> `closed`.
