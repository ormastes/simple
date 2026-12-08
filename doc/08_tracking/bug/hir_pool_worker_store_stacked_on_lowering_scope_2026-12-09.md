# HIR pool worker: the cache store ran on top of the dead parse AST and lowering scratch

Status: FIXED on `work/hir-worker-rss-20261208` (PR pending). Follows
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
magic, source path, parser record, parser binding, module name, module path,
blob digest, blob), ends the lowering scope, and runs the unchanged
`hir_cache_store_encoded_in_owned_scope` in a second scope from the bytes it
reads back. Only a bool crosses the scope boundary. The blob cannot cross by
promotion: allocations outside a scope are never freed, and the mean entry is
~1.3 MB, so promoting would keep ~2.5 GB over a pool. The key sidecar is
written after the store, inside the second scope; the hand-off is removed.

- A hand-off that is not this module's complete stage (another source path,
  wrong magic, truncated header, digest mismatch) or a second scope that
  cannot open refuses the store: the row finishes PASS+UNCACHED, as any other
  store refusal. The decode never runs unscoped.
- If nothing can be staged (no ledger directory, a codec refusal's empty blob,
  a failed write) the store runs in the lowering scope as before.
- The archive route keeps its in-scope store (its publisher needs the body).
- Ledger listers read only `.claim`/`.terminal`; a `.hirstage` left by a
  killed worker is ignored and overwritten by the row's next owner.

Spec: `test/01_unit/compiler/driver/hir_shard_stage_v1_spec.spl` (8 cases:
byte-for-byte round trip incl. newline-only and newline-free blobs and a real
ledger file; refused: another module's stage, a tampered blob, a truncated
header, a wrong magic, an empty source path, an empty blob, a wrong digest, a
multi-line or empty header field). Red on the base tree (module absent,
`outcome=ERROR executed=0`), green on the branch (8/8), Rust seed runner.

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

(pending)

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

## Not done

- Parse + lowering (1.3-1.9 GB per large source) is now the worker's peak
  owner; the codec working sets and the runtime scope-end tail are next.
- The pool-run floor growth (1.1 GB in the replay vs 1.6-2.0 GB between
  modules in FF) is not attributed.
- The default `--entry-closure` route is broken on this tree (above); no
  measurement covers it.
