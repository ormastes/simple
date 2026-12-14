# HIR pool worker: the cache store ran on top of the dead parse AST and lowering scratch

Status: FIXED by #15590 (merged 2026-12-08, `5714e177027`); follow-up on
`work/hir-stage-followup-20261209` (cost, cleanup, cache key). The hand-off's
per-row cost (`BUG-HIR-STAGE-HANDOFF-ROW-COST-20261209`) is FIXED by #15702. Follows
`hir_pool_coordinator_unscoped_poll_growth_2026-12-08.md` "Not done": with the
coordinator at ~0.58 GB, each HIR pool worker peaked at 4.5-5.0 GB on the full
CLI and owned the process tree's peak.

## Symptom

Full-CLI `native-build` (Stage 3 argv/env, 1,903 closure modules). A HIR pool
worker does not grow with the pool. It sits at a floor and spikes for 10-25 s
on each very large source, then drops back when the module's scope ends. In
FF (coordinator lane, tree `3bee356e703`) the two workers peaked at
`hir_codec.spl` (4,678 MiB) and `expr_dispatch.spl` (5,007 MiB); between
modules they sat at 1.6-2.0 GB.

## Attribution

Single-worker replay (below), probe binary with `SIMPLE_PHASE_RSS=1` marks
inside `lower_streaming_hir_shard_receipt_transaction_v1` and the cache store.
RSS in MiB; nothing in the scope is freed before it ends, so each mark minus
the one before is that phase's live allocation.

| phase | `generated/hir_codec.spl` (432 KB) | `expr_dispatch.spl` (763 KB) | `switch_operators_calls.spl` (770 KB) |
|---|---|---|---|
| floor at transaction start | 1,152 | 1,341 | 1,320 |
| full parse (AST) | +906 | +1,084 | +254 |
| HIR lowering | +712 | +779 | +1,081 |
| representation binding | +32 | +31 | +16 |
| encode (blob 5.9 / 7.0 / 7.7 MB) | +310 | +178 | +366 |
| store: decode check | +442 | +157 | +182 |
| store: sampled self-check (decode + re-encode) | +673 | not drawn | not drawn |
| store: entry text + write | +133 | +296 | +171 |
| scope-end tail (before reclamation) | +248 | ~+100 | ~+75 |
| **peak** | **4,609** | **3,963** | **3,464** |

The parse/lowering split varies between files (`switch_operators_calls`
restored more of its parse from the frontend cache), so read the two rows
together: 1.3-1.9 GB per large file.

Owners, in order of size on the peak module:

1. **The store, stacked on dead memory (fixed here).** Decode, self-check and
   entry text (1.25 GB on `hir_codec`) ran inside the lowering scope, after
   the AST and lowering scratch (1.6 GB) were dead but not yet reclaimed.
2. Parse + lowering working set (1.3-1.9 GB for a 0.4-0.8 MB source).
   Frontend/HIR lowering; not changed here.
3. Floor: 1.1-1.3 GB in the replay (frozen surfaces, ~0.4 GB process floor);
   1.6-2.0 GB between modules in a full pool run. The pool-run growth is not
   attributed. Parse-phase growth belongs to the `module_surface_registry`
   lane.
4. Encode/decode working sets (178-673 MiB for 6-7.7 MB blobs): the codec
   (`hir_codec.spl`), another lane.
5. Scope-end tail, up to 250 MiB and 7-10 s per large module: the runtime's
   reclamation, not changed here.

## Fix

On the default shard route the worker writes the encoded body to a
`.hirstage` hand-off in its ledger directory (`driver_hir_shard_stage_v1.spl`:
magic, source path, transaction cache key, parser record, parser binding,
module name, module path, blob digest, blob), ends the lowering scope, and
runs the unchanged `hir_cache_store_encoded_in_owned_scope` in a second scope
from the bytes it reads back. Only a bool crosses the scope boundary. The blob
cannot cross by promotion: allocations outside a scope are never freed, and
the mean entry is ~1.3 MB, so promoting would keep ~2.5 GB over a pool. The
key sidecar is written after the store, inside the second scope.

- The hand-off is read back by the same process moments later, so it is
  written plainly: no fsync, no temp file and rename (follow-up; #15590 used
  `file_atomic_write`). Neither side re-hashes the blob: the store's decode
  (`hir_encoded_body_decode_v1`) already checks it against the encoder's
  digest, so a torn or altered blob is refused there with its own reason.
- The reader refuses a hand-off with another source path, another cache key,
  a wrong magic, a truncated header or an empty field, and removes the file
  whatever it holds. A missing or refused hand-off prints `staged store
  refused: stage hand-off unreadable`, never the cache's last refusal reason
  (that one belongs to another module). The row finishes PASS+UNCACHED.
- No second scope: refused and the hand-off removed. Storing anyway would run
  the decode and self-check unscoped and keep them for the worker's life.
- The pause, promotion and publication failure exits of the lowering scope
  remove the hand-off without storing. Before #15590 the store had already
  run on those paths; it is not restored because they fail the transaction
  (`exit(1)` or status -1), so the row never becomes CACHE_STORED and is
  lowered again, and a store there would decode in a scope the transaction
  no longer owns.
- If nothing can be staged (no ledger directory, a codec refusal's empty blob,
  a failed write) the store runs in the lowering scope as before; a failed
  write leaves no file.
- I/O binding: the stage module imports `file_write` and
  `file_read_nullable` from `std.nogc_sync_mut.io_runtime`
  (`io_runtime.spl:274`). The `file_write` at `io/file_ops.spl:188` is a
  private (`fn`) legacy provider and does not bind here.
- Size headroom: both go through the text session codec, capped at
  16 MiB (`FILE_TEXT_DEFAULT_LIMIT`, `file_text_session.spl:21`). The largest
  full-CLI entry is 7.67 MB (`switch_operators_calls`), 2.2x under the cap.
  An over-cap frame fails the write and silently falls back to the in-scope
  store, which is exactly the peak-setting case, so a source that grows its
  entry past 16 MiB loses the fix without a diagnostic.
- The archive route keeps its in-scope store (its publisher needs the body).
- Ledger listers read only `.claim`/`.terminal`; a `.hirstage` left by a
  killed worker is ignored and overwritten by the row's next owner.

Spec: `test/01_unit/compiler/driver/hir_shard_stage_v1_spec.spl` (13 cases:
byte-for-byte round trip incl. newline-only and newline-free blobs; refused:
another source path, another or empty cache key, a truncated header, a wrong
magic, an empty blob or header field; an altered blob passes the reader with
its recorded digest for the store to refuse; write/take through a real ledger
directory leaves no file, a second take finds nothing, a longer leftover is
overwritten, a failed or unframeable write returns false and leaves no file,
an unreadable or other-key hand-off is removed while refused, and discard
removes only its own row). #15590's 8 cases were red on its base (module
absent). The follow-up spec was red on #15590 (its 12-case draft: 10 failed)
and is green on the follow-up (13/13), Rust seed runner.
`driver_hir_shard_stage_publish_v1` itself (scope + store) is covered by the
replay and test_runner_new runs below, not by a unit spec: it lives in the
lowering module, whose import closure is the whole compiler.

## Measurements

Binaries built by the seed from the lane worktree, tree `cc69c198833`
(release/1.0.0 with #15533); runs compile a pinned detached worktree of the
same sha (`/home/yoon/dev/simple-hir-worker-rss-run-20261208`) for both
sides. Base stage2 `2bcfff919dd0f4af`, fix `cc50d86efe27a186`.

**All runs use `SIMPLE_FILE_WORKERS=0`.** On `cc69c198833` the default
`--entry-closure` route (unified file-worker pool, 9383f644dd9) fails before
HIR: the worker prints `ERROR: file not found: --target` / `Core commands
unavailable: generated CLI surface is stale` and the build exits 1 after
2.4 min. Not this lane's code; reported, not fixed.

### Single-worker replay

`replay.shs`: a capture run of the full CLI (shard route) is stopped after a
few HIR terminals; its worker argv/env and ledger are reused, every closure
module except the three targets gets a foreign claim + terminal, and the
worker runs alone with an empty HIR cache (16 GiB cgroup). The closure
request identity binds the binary, so each binary has its own capture.

| run | binary | order | process VmHWM | `hir_codec` | `switch_operators_calls` | `expr_dispatch` |
|---|---|---|---|---|---|---|
| RB1 | base | 1st | 4,609 MiB | 4,412 | 3,446 | 3,961 |
| RF1 | fix | 2nd | 3,480 MiB | 3,322 | 2,981 | 3,398 |

(Per-module columns: 1 s sampler maximum between claim and terminal.)

HIR cache entries of the three targets: identical after removing the three
producer-identity lines (line 1 header with lane and frontend exe digest,
line 2 checksum over the rest, line 4 parser binding). The parser binding was
recomputed from each side's own header and matches both sides
(`sha256("parser-classification-v1\n" key "\n" module "\n" sha256(relpath)
"\n" sha256(source) "\n" header)`), so the entries differ only by producer
identity. Terminals `PASS CACHE_STORED`, `.hirkey` sidecars identical, no
`.hirstage` left.

### Full CLI

`run_full.shs`, Stage 3 argv/env, shard route, 16 GiB cgroup, stopped when
the HIR pool reports completion. Fix first (`FULLF`), then base (`FULLB`),
same run worktree. On both sides the pool ran one live worker at a time
(`peak_live_workers=1/1`) and the first two workers crashed after ~1 h each
(`status=CRASH exit=-1`, 1,066/746 and 1,055/749 claims), each leaving the
module it held unfinished: `failed_workers=2 failed_modules=6` on both sides,
the same four FAILED isel/array-move rows, and two CRASH rows that differ only
by which module was in flight. Not caused by this change; not investigated.

| | base | fix |
|---|---|---|
| worker VmHWM, max over the 3 workers | 4,018 MiB | 3,645 MiB |
| `expr_dispatch.spl` (1 s sampler) | 3,977 | 3,582 |
| `generated/hir_codec.spl` | 3,966 | 3,299 |
| `method_calls_literals.spl` | 3,568 | 3,321 |
| `driver_aot_native_output.spl` | 3,581 | 2,847 |
| worker median RSS (floor proxy) | 1,549-1,568 | 1,470-1,520 |
| HIR pool start to completion | 7,860 s | 7,959 s (+1.3 %) |
| sum of claim-to-terminal times, 1,903 rows | 6,534 s | 6,702 s (+2.6 %) |

### Cost of the hand-off (#15590 as merged)

The hand-off is not free. test_runner_new (263 stores, fix first): sum of
claim-to-terminal times 164.9 s vs 150.8 s, +14.1 s (+9.4 %), 211 of 263 rows
slower. Full CLI: +2.6 % (table above). Per stored module #15590 added an
fsync'd temp-file write and rename of the ~1.3 MB frame, a read, a delete,
a re-hash of the blob on each side, and a second full frame copy for the
reader's validation. The follow-up (`work/hir-stage-followup-20261209`)
writes the frame plainly (no fsync, no rename: the same process reads it
back), drops both re-hashes (the store's decode already checks the blob
against the encoder's digest), and parses without re-framing.

Cost runs on test_runner_new (shard route, fresh cache scope, same run
worktree, 263 HIR stores each; shared host, load average 10-16). Binaries:
base `2bcfff919dd0f4af`, fix1 = #15590 `cc50d86efe27a186`, fix2 = follow-up
`bb36880beaed6a76` (all on tree `cc69c198833`; fix2 = #15590 + follow-up).

| run | order | HIR pool first claim to last terminal | sum of rows | whole build | worker VmHWM |
|---|---|---|---|---|---|
| TF (fix1) | pair 1, 1st | 165 s | 164.9 s | 19:12 | 1,879 MiB |
| TB (base) | pair 1, 2nd | 151 s | 150.8 s | 21:11 | 1,869 MiB |
| TB2 (base) | trio, 1st | 175 s | 174.2 s | 22:03 | 1,871 MiB |
| TF2B (fix2) | trio, 2nd | 204 s | 202.9 s | 23:57 | 1,873 MiB |
| TF1B (fix1) | trio, 3rd | 191 s | 190.5 s | 22:07 | 1,871 MiB |

Per-row median ratios (claim to terminal, same module): fix1/base 1.06 and
1.08, fix2/base 1.17, fix2/fix1 1.04 (p25-p75 0.93-1.30). Base itself moved
151 -> 175 s between runs, so the host noise is as large as the effect. What
the runs do show: the hand-off costs time (fix/base > 1 in every pairing, 4
of 4), and the follow-up did not measurably recover it. Not shown: where it
goes. The follow-up removed the fsync, the rename, two blob re-hashes and one
frame copy, so what remains per module is a plain 1.3 MB write and read plus
the frame and blob copies. A first fix2 build also lost every store (reader
refused 263/263; the seed's native `[text].get(i)` returns None for i >= 1,
`seed_native_text_array_get_index1_none_2026-12-09.md`), fixed by direct
indexing before these runs.

Fixed by #15702 (`bc81fccf234`), tracked as `BUG-HIR-STAGE-HANDOFF-ROW-COST-20261209` (owner rule:
perf regressions are filed): the HIR pool on
test_runner_new is ~6-17 % slower per row with the hand-off. Next steps, in
order: time the write and read per module with phase marks on a quiet host;
if the file I/O or the text/bytes conversion dominates, pass the blob to the
second scope as bytes (no text encode) or mmap it; if the remainder is the
second scope's begin/end, keep the store in the lowering scope for small
modules (the hand-off only pays for itself on the few large sources that
set the peak).

Resolution: #15702 removed the conversion and kept small modules local. Raw C-ABI text I/O
(`file_write_raw_text` / `file_read_raw_text_nullable`) replaced the boxed
text<->bytes conversion, and blobs under 256 KiB stay in the lowering
scope. An independent A/B on seed `c51f041049ac5486` measured one
1,300,236 B row's write+take at 52.8 / 73.0 ms (old) vs 4.2 / 2.2 ms (new)
median, process RSS ~212 MB vs ~143 MB, with byte-identical frames (ASCII
and UTF-8). The native per-row ratio on test_runner_new was not
re-measured; see the bug's db shard, log line 1.

### test_runner_new

Fresh cache scope per run, fix first (`TF`, 19:12) then base (`TB`, 21:11),
both exit 0, both `[hir-cache] stores=263` from one completed pool worker.

- objects: 276 vs 276, identical as content-hash multisets;
- SMF parts: 263 vs 263, identical;
- HIR cache entries: 263 vs 263, same names (keys), identical after removing
  the three producer-identity lines;
- output directory: `app` and `lib/*` identical; `app.aspk.lib.sdn`
  identical after replacing the run directory;
- capsule receipts: 233 vs 233 with the same module, object size and object
  digest; the rest of each receipt carries the run's cache scope and paths;
- no `.hirstage` left in either ledger.

### Native receipt, follow-up (fix2)

Binary `bb36880beaed6a76`, seed-built from tree `dfd59853102` plus the
follow-up in the working tree: its `driver_hir_shard_stage_v1.spl` is blob
`338249030ec`, the blob of that file at `5773480c23b`, and its lowering diff
against `dfd59853102` hashes the same as `0d523a6bafc`'s lowering hunks
(`ce8d46f2e82abc9e`). Run `TF2B` (test_runner_new, shard route, fresh cache
scope) against `TB2` (base `2bcfff919dd0f4af`):

- 263/263 terminals `PASS CACHE_STORED`; `[hir-cache] stores=263 refused=0`;
  0 `staged store refused` lines; 0 `.hirstage` left;
- `.hirkey` sidecars 263/263 identical to base except line 3, the parser
  binding (a hash over the producer header); on both sides every sidecar's
  binding equals line 4 of its own cache entry (263/263);
- HIR cache entries 263/263, same keys, identical after removing the three
  producer-identity lines;
- objects 276/276 and SMF parts 263/263 identical as content multisets.

## Not done

- Parse + lowering (1.3-1.9 GB per large source) is now the worker's peak
  owner; the codec working sets and the runtime scope-end tail are next.
- The pool-run floor growth (1.1 GB in the replay vs 1.6-2.0 GB between
  modules in FF) is not attributed.
- The default `--entry-closure` route is broken on this tree (above); no
  measurement covers it.
