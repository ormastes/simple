# Default cache existence + size-capped LRU eviction

> Two defects, one spec.

<details>
<summary>Full Scenario Manual</summary>

# Default cache existence + size-capped LRU eviction

Two defects, one spec.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Infrastructure |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/cache_dir_evict_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

**Brief:** doc/01_research/compiler/hardening/simple_hardening_plan_2026-08-21.md §27

Two defects, one spec.

1. `frontend_parse_cache_scope()` memoized a NEGATIVE result, so any process
   that parsed before the driver published `SIMPLE_FRONTEND_CACHE_SCOPE`
   latched the parse cache OFF for its whole lifetime — the cache dir default
   was never the problem, the scope gate was.
   (doc/08_tracking/bug/frontend_parse_cache_scope_memo_latches_off_2026-08-23.md)

2. Nothing ever bounded the flat entry caches. `build/bootstrap/native_cache/
   <lane>/{frontend,hir}` grew without limit across scopes forever.

Contract:
- a scope published AFTER a first (empty) read is still observed — no latch;
- `cache_dir_max_bytes()` defaults to 512 MiB and honours `SIMPLE_CACHE_MAX_BYTES`;
- eviction under the cap is a no-op;
- eviction over the cap removes least-recently-modified entries until under it;
- `*.tmp` in-flight stores and entries inside the grace window are NEVER
  evicted (crash safety: no live build's entry is pulled out from under it).

Pre-fix this spec fails: `compiler.frontend.cache_dir_evict` does not exist,
and the memo latch keeps the scope empty after a late publish.

## Scenarios

#### does not latch the frontend cache off when the scope is published late

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val _clear = env_set("SIMPLE_FRONTEND_CACHE_SCOPE", "")
assert_equal(frontend_parse_cache_scope(), "", "no scope published yet")
assert_false(frontend_parse_cache_enabled(), "cache is off without a scope")
val _set = env_set("SIMPLE_FRONTEND_CACHE_SCOPE", "late-published-scope")
assert_equal(frontend_parse_cache_scope(), "late-published-scope",
             "a late publish must be observed, not shadowed by a memoized empty")
assert_true(frontend_parse_cache_enabled(), "cache is on once a scope exists")
```

</details>

#### stores and reloads an exact cache payload through the canonical owner

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val _root = env_set("SIMPLE_FRONTEND_CACHE_DIR", SCRATCH)
val _made = dir_create_all(SCRATCH)
val key = "owner-roundtrip"
assert_true(frontend_parse_cache_store(key, "payload", sha256_text("owner-roundtrip source")), "cache store succeeds")
assert_equal(frontend_parse_cache_load(key, sha256_text("owner-roundtrip source")), "payload", "cache payload round-trips")
val _clean = file_delete(SCRATCH + "/" + key + ".fpc")
```

</details>

#### defaults the cap to 512 MiB and honours SIMPLE_CACHE_MAX_BYTES

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val _c = env_set("SIMPLE_CACHE_MAX_BYTES", "")
assert_equal(CACHE_DEFAULT_MAX_BYTES, 2147483648, "default constant is 2 GiB")
assert_equal(cache_dir_max_bytes(), CACHE_DEFAULT_MAX_BYTES, "default cap is 2 GiB")
val _s = env_set("SIMPLE_CACHE_MAX_BYTES", "12345")
assert_equal(cache_dir_max_bytes(), 12345, "env override wins")
val _s0 = env_set("SIMPLE_CACHE_MAX_BYTES", "0")
assert_equal(cache_dir_max_bytes(), 0, "zero disables eviction")
val _sg = env_set("SIMPLE_CACHE_MAX_BYTES", "200G")
assert_equal(cache_dir_max_bytes(), 214748364800, "200G parses as 200 GiB")
val _sm = env_set("SIMPLE_CACHE_MAX_BYTES", "512M")
assert_equal(cache_dir_max_bytes(), 536870912, "512M parses as 512 MiB")
val _sk = env_set("SIMPLE_CACHE_MAX_BYTES", "64kib")
assert_equal(cache_dir_max_bytes(), 65536, "lowercase kib suffix supported")
val _sbad = env_set("SIMPLE_CACHE_MAX_BYTES", "200X")
assert_equal(cache_dir_max_bytes(), CACHE_DEFAULT_MAX_BYTES, "invalid suffix falls back safely")
val _sovf = env_set("SIMPLE_CACHE_MAX_BYTES", "99999999T")
assert_equal(cache_dir_max_bytes(), CACHE_DEFAULT_MAX_BYTES, "overflow falls back safely")
val _r = env_set("SIMPLE_CACHE_MAX_BYTES", "")
```

</details>

#### sweeps only on the interval

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
assert_false(cache_dir_evict_due(0), "no sweep before any store")
assert_false(cache_dir_evict_due(1), "no sweep on every store")
assert_true(cache_dir_evict_due(CACHE_EVICT_SWEEP_INTERVAL), "sweep on the interval")
```

</details>

#### is a no-op under the cap and a no-op for a zero cap

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val _d = dir_create_all(SCRATCH)
write_entry("a.fpc", 100)
assert_equal(cache_dir_evict_to_cap(SCRATCH, ".fpc", 1000000), 0, "under the cap evicts nothing")
assert_equal(cache_dir_evict_to_cap(SCRATCH, ".fpc", 0), 0, "a zero cap disables eviction")
assert_true(file_exists(SCRATCH + "/a.fpc"), "entry survives")
```

</details>

#### never evicts an in-flight .tmp or a fresh entry

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val _d = dir_create_all(SCRATCH)
write_entry("b.fpc.4242.tmp", 64)
write_entry("c.fpc", 64)
assert_true(file_exists(SCRATCH + "/b.fpc.4242.tmp"), "fixture tmp written")
assert_true(file_exists(SCRATCH + "/c.fpc"), "fixture entry written")
# Cap of 1 byte: everything eligible would go. Nothing is eligible,
# because the .tmp has the wrong suffix and c.fpc is inside the grace
# window -- this is the crash-safety guarantee.
assert_equal(cache_dir_evict_to_cap(SCRATCH, ".fpc", 1), 0,
             "a live build's entries are never evicted")
assert_true(file_exists(SCRATCH + "/b.fpc.4242.tmp"), "in-flight store survives")
assert_true(file_exists(SCRATCH + "/c.fpc"), "fresh entry survives")
```

</details>

#### reports a missing directory as nothing evicted

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
assert_equal(cache_dir_evict_to_cap(SCRATCH + "/absent", ".fpc", 1), 0,
             "a missing cache dir is not an error")
```

</details>

#### orders heap candidates by mtime then discovery order

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val plan = _CacheDirEvictPlan.empty()
plan.account_entry("first-equal", 10, 100, 1000)
plan.account_entry("oldest", 10, 50, 1000)
plan.account_entry("second-equal", 10, 100, 1000)
plan.prepare()

assert_equal(plan.oldest_path(), "oldest", "lower mtime is evicted first")
plan.pop_oldest()
assert_equal(plan.oldest_path(), "first-equal",
             "the first discovered equal-mtime entry wins the tie")
plan.pop_oldest()
assert_equal(plan.oldest_path(), "second-equal",
             "the later equal-mtime entry remains second")
```

</details>

#### accounts protected bytes and admits the exact grace boundary

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val plan = _CacheDirEvictPlan.empty()
plan.account_entry("future", 7, 1001, 1000)
plan.account_entry("inside-grace", 11, 701, 1000)
plan.account_entry("at-boundary", 13, 700, 1000)

assert_equal(plan.total_bytes(), 31,
             "fresh and future entries still count toward the directory cap")
assert_equal(plan.candidate_count(), 1,
             "only an entry at least 300 seconds old is eligible")
plan.prepare()
assert_equal(plan.oldest_path(), "at-boundary",
             "the exact grace boundary is eligible, matching the original condition")
```

</details>

#### does not credit failed deletes and stops exactly at the cap

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val plan = _CacheDirEvictPlan.empty()
plan.account_entry("delete-fails", 10, 10, 1000)
plan.account_entry("delete-succeeds", 10, 20, 1000)
plan.account_entry("protected", 10, 999, 1000)
plan.prepare()

assert_true(plan.over_cap(20), "30 accounted bytes exceed the 20-byte cap")
val failed_size = plan.oldest_size()
plan.pop_oldest()
plan.record_delete(failed_size, false)
assert_equal(plan.total_bytes(), 30, "a failed unlink frees no accounted bytes")
assert_equal(plan.removed_count(), 0, "a failed unlink is not reported as removed")
assert_true(plan.over_cap(20), "eviction continues after a failed unlink")

val deleted_size = plan.oldest_size()
plan.pop_oldest()
plan.record_delete(deleted_size, true)
assert_equal(plan.total_bytes(), 20, "a confirmed unlink subtracts its exact size")
assert_equal(plan.removed_count(), 1, "only confirmed unlinks are counted")
assert_false(plan.over_cap(20), "equality with the cap terminates eviction")
```

</details>

#### unlinks .spab.seal sidecar with evicted .spab and reaps aged orphan .seal in flat cache

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val flat_dir = SCRATCH + "/flat-spab"
val _d = dir_create_all(flat_dir)
val _w1 = file_write_exact(flat_dir + "/victim.spab", "012345678901234567890123456789")
val _w2 = file_write_exact(flat_dir + "/victim.spab.seal", "0123456789")
val _w3 = file_write_exact(flat_dir + "/orphan.spab.seal", "0123456789")
# Future clock past grace window (now + 1 hour ~ year 2100 epoch bound safe)
val removed = _cache_dir_evict_to_cap_at(flat_dir, ".spab", 10, 4102444800)
assert_equal(removed, 1, "evicts primary .spab entry")
assert_false(file_exists(flat_dir + "/victim.spab"), "evicted .spab removed")
assert_false(file_exists(flat_dir + "/victim.spab.seal"), "evicted .spab.seal sidecar removed")
assert_false(file_exists(flat_dir + "/orphan.spab.seal"), "aged orphan .spab.seal reaped")
```

</details>

#### evicts .spab + .seal sidecar and reaps aged orphan .seal across sharded subdirectories

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tree_dir = SCRATCH + "/tree-spab/artifacts/v1/sha256"
val _da = dir_create_all(tree_dir + "/aa")
val _db = dir_create_all(tree_dir + "/bb")
val _w1 = file_write_exact(tree_dir + "/aa/first.spab", "012345678901234567890123456789")
val _w2 = file_write_exact(tree_dir + "/aa/first.spab.seal", "0123456789")
val _w3 = file_write_exact(tree_dir + "/bb/orphan.spab.seal", "0123456789")
val _w4 = file_write_exact(tree_dir + "/bb/inflight.spab.tmp", "0123456789")
val summary = cache_dir_evict_tree_to_cap_v1(CacheTreeEvictRequestV1(
    root_dir: SCRATCH + "/tree-spab",
    suffix: ".spab",
    max_bytes: 5,
    now_override_secs: 4102444800))
assert_equal(summary.removed, 1, "evicts sharded .spab entry")
assert_equal(summary.remaining_bytes, 0, "accounts both .spab and .seal bytes")
assert_false(file_exists(tree_dir + "/aa/first.spab"), "sharded .spab removed")
assert_false(file_exists(tree_dir + "/aa/first.spab.seal"), "sharded .spab.seal sidecar removed")
assert_false(file_exists(tree_dir + "/bb/orphan.spab.seal"), "sharded orphan .spab.seal reaped")
assert_true(file_exists(tree_dir + "/bb/inflight.spab.tmp"), "in-flight .tmp never touched")
```

</details>

#### enforces a combined byte cap across flat .fpc and sharded .spab entries

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fe_dir = SCRATCH + "/combined-fe"
val spab_dir = fe_dir + "/artifacts/v1/xxh3/aa"
val _d = dir_create_all(spab_dir)
val _w1 = file_write_exact(fe_dir + "/old1.fpc", "01234567890123456789")
val _w2 = file_write_exact(spab_dir + "/keep2-sha256-cdigest.spab", "01234567890123456789")
val _w3 = file_write_exact(spab_dir + "/keep2-sha256-cdigest.spab.seal", "0123456789")
val _w4 = file_write_exact(fe_dir + "/old1.u006", "conflict-evicted")
val _w5 = file_write_exact(fe_dir + "/keep2.u006", "conflict-live-spab")
val _w6 = file_write_exact(fe_dir + "/orphan.u006", "conflict-orphan")
val _w7 = file_write_exact(fe_dir + "/orphan.pwarn", "pwarn-v1")
val removed = _cache_dir_evict_frontend_to_cap_at(fe_dir, 35, 4102444800)
assert_equal(removed, 1, "combined sweep evicts oldest across .fpc and .spab")
val rem = (if file_exists(fe_dir + "/old1.fpc"): 20 else: 0) + (if file_exists(spab_dir + "/keep2-sha256-cdigest.spab"): 30 else: 0)
assert_true(rem <= 35, "remaining frontend bytes fit within shared cap")
assert_false(file_exists(fe_dir + "/old1.u006"), "evicted .fpc removes orphan .u006")
assert_true(file_exists(fe_dir + "/keep2.u006"), "u006 preserved when matching .spab survives")
assert_false(file_exists(fe_dir + "/orphan.u006"), "orphan .u006 reaped even when artifacts/v1 exists")
assert_false(file_exists(fe_dir + "/orphan.pwarn"), "orphan parser warnings reaped during combined eviction")
```

</details>

#### cleans .u006 sidecars on pure .fpc eviction and deletes cleared .u006 files

<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fpc_only = SCRATCH + "/pure-fpc-u006"
val _d = dir_create_all(fpc_only)
val _w1 = file_write_exact(fpc_only + "/k1.fpc", "01234567890123456789")
val _w2 = file_write_exact(fpc_only + "/k1.u006", "conflict")
val _w3 = file_write_exact(fpc_only + "/orphan.u006", "stale")
val _w4 = file_write_exact(fpc_only + "/k1.pwarn", "pwarn-v1")
assert_equal(_cache_dir_evict_to_cap_at(fpc_only, ".fpc", 5, 4102444800), 1, "evicts k1.fpc")
assert_false(file_exists(fpc_only + "/k1.u006"), "evicted .fpc removes .u006 sidecar")
assert_false(file_exists(fpc_only + "/orphan.u006"), "aged orphan .u006 reaped")
assert_false(file_exists(fpc_only + "/k1.pwarn"), "eviction reaps warning sidecar")

val _scope = env_set("SIMPLE_FRONTEND_CACHE_SCOPE", "u006-delete-scope")
val _root = env_set("SIMPLE_FRONTEND_CACHE_DIR", fpc_only)
assert_true(frontend_parse_cache_store_parser_warnings("k2", "cold-source", ["old warning"]), "store warning sidecar")
assert_true(frontend_parse_cache_load_parser_warnings("k2", "new-source").is_none(), "different source cannot replay stale warnings")
assert_equal(frontend_parse_cache_load_parser_warnings("k2", "cold-source") ?? [], ["old warning"], "same source replays its warnings")
assert_true(frontend_parse_cache_store_unit_conflicts("k2", ["SPL-UNIT-006 test"]), "writes non-empty .u006")
assert_true(file_exists(fpc_only + "/k2.u006"), "k2.u006 created")
assert_true(frontend_parse_cache_store_unit_conflicts("k2", []), "clears .u006 on clean parse")
assert_false(file_exists(fpc_only + "/k2.u006"), "empty .u006 file removed instead of zero-byte residue")
assert_equal(frontend_parse_cache_load_unit_conflicts("k2").len(), 0, "cleared .u006 loads empty")
```

</details>

#### reaps aged .tmp and .tmp.<pid>.<seq> files in sharded tree and skips coordination subtrees

<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tree_dir = SCRATCH + "/reap-tree/artifacts/v1/xxh3/cc"
val coord_dir = SCRATCH + "/reap-tree/queue-123-0"
val _d = dir_create_all(tree_dir)
val _dc = dir_create_all(coord_dir)
val _w1 = file_write_exact(tree_dir + "/crashed.spab.tmp", "partial")
val _w2 = file_write_exact(tree_dir + "/crashed.spab.tmp.529858.42", "partial-atomic")
val _w3 = file_write_exact(SCRATCH + "/reap-tree/crashed.fpc.tmp.529858.43", "partial-fpc")
val _w4 = file_write_exact(coord_dir + "/inflight.claim.tmp", "keep-in-queue")
assert_equal(cache_dir_reap_stale_tmp_v1(SCRATCH + "/reap-tree"), 0, "fresh .tmp and .tmp.* preserved on wall clock")
assert_true(file_exists(tree_dir + "/crashed.spab.tmp"), "fresh .tmp survives")
assert_true(file_exists(tree_dir + "/crashed.spab.tmp.529858.42"), "fresh .tmp.<pid>.<seq> survives")
assert_true(file_exists(SCRATCH + "/reap-tree/crashed.fpc.tmp.529858.43"), "fresh top-level .fpc.tmp.<pid>.<seq> survives")
assert_equal(cache_dir_reap_stale_tmp_v1(SCRATCH + "/reap-tree", 4102444800), 3, "aged .tmp and .tmp.<pid>.<seq> reaped")
assert_false(file_exists(tree_dir + "/crashed.spab.tmp"), "aged .tmp deleted")
assert_false(file_exists(tree_dir + "/crashed.spab.tmp.529858.42"), "aged .spab.tmp.<pid>.<seq> deleted")
assert_false(file_exists(SCRATCH + "/reap-tree/crashed.fpc.tmp.529858.43"), "aged .fpc.tmp.<pid>.<seq> deleted")
assert_true(file_exists(coord_dir + "/inflight.claim.tmp"), "coordination subtree skipped by .tmp reaper")
```

</details>

#### handles long (> 260 char) paths cleanly via host_path_native

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val seg = "long_cache_segment_0123456789abcdef0123456789abcdef"
val deep_dir = SCRATCH + "/" + seg + "/" + seg + "/" + seg + "/" + seg + "/" + seg
val spab_dir = deep_dir + "/artifacts/v1/xxh3/dd"
val _d = dir_create_all(spab_dir)
val _w1 = file_write_exact(spab_dir + "/entry-sha256-long.spab", "01234567890123456789")
val _w2 = file_write_exact(spab_dir + "/entry-sha256-long.spab.seal", "0123456789")
val removed = _cache_dir_evict_frontend_to_cap_at(deep_dir, 5, 4102444800)
assert_equal(removed, 1, "long-path .spab entry evicted")
assert_false(file_exists(spab_dir + "/entry-sha256-long.spab"), "long-path .spab deleted")
assert_false(file_exists(spab_dir + "/entry-sha256-long.spab.seal"), "long-path .seal deleted")
```

</details>

#### never evicts front-end entries written since the running build started

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# 2026-11-30 Stage 4 relaunch: the closure stores more than the cap and
# each launch evicted its own parse-phase entries (grace window only).
val fe_dir = SCRATCH + "/build-epoch-fe"
val spab_dir = fe_dir + "/artifacts/v1/xxh3/aa"
val _d = dir_create_all(spab_dir)
val _w1 = file_write_exact(fe_dir + "/live1.fpc", "01234567890123456789")
val _w2 = file_write_exact(spab_dir + "/live2-sha256-cdigest.spab", "01234567890123456789")
# The build started a minute before both entries were written.
val _epoch = env_set("SPL_CACHE_BUILD_EPOCH_SECS", "{time_now_seconds() - 60}")
val kept = _cache_dir_evict_frontend_to_cap_at(fe_dir, 5, 4102444800)
# Outside a build they are evicted as before.
val _later = env_set("SPL_CACHE_BUILD_EPOCH_SECS", "")
val live1_kept = file_exists(fe_dir + "/live1.fpc")
val live2_kept = file_exists(spab_dir + "/live2-sha256-cdigest.spab")
val evicted = _cache_dir_evict_frontend_to_cap_at(fe_dir, 5, 4102444800)
val _unset = env_set("SPL_CACHE_BUILD_EPOCH_SECS", "")
assert_equal(kept, 0, "running build's own entries are not candidates")
assert_true(live1_kept, "own .fpc kept over the cap")
assert_true(live2_kept, "own .spab kept over the cap")
assert_equal(evicted, 2, "without a running build the entries are evicted as before")
```

</details>

#### evicts aged .tldr and .tldrs entries under frontend tldr/ within the shared cap

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val fe_dir = SCRATCH + "/combined-tldr"
val tldr_mod_dir = fe_dir + "/tldr/compiler/hir"
val _d = dir_create_all(tldr_mod_dir)
val _w1 = file_write_exact(tldr_mod_dir + "/a.tldr", "01234567890123456789")
val _w2 = file_write_exact(tldr_mod_dir + "/a.tldrs", "01234567890123456789")
val _w3 = file_write_exact(tldr_mod_dir + "/a.tldr.tmp", "inflight")
val kept = _cache_dir_evict_frontend_to_cap_at(fe_dir, 10, time_now_seconds())
assert_equal(kept, 0, "fresh .tldr/.tldrs entries within grace window survive")
val evicted = _cache_dir_evict_frontend_to_cap_at(fe_dir, 10, 4102444800)
assert_equal(evicted, 2, "aged .tldr and .tldrs entries are evicted under cap")
assert_false(file_exists(tldr_mod_dir + "/a.tldr"), "evicted .tldr removed")
assert_false(file_exists(tldr_mod_dir + "/a.tldrs"), "evicted .tldrs removed")
assert_true(file_exists(tldr_mod_dir + "/a.tldr.tmp"), "in-flight .tldr.tmp never evicted")
```

</details>


</details>
