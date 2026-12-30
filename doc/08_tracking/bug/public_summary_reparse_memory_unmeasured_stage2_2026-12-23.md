# The memory cost of the summary re-parse isolation is not measured on a Stage 2

- Status: closed (fixed; measured and inspected on Stage 2 `rc.86` 2026-12-27 — see `doc/08_tracking/evidence/wave4q_stage2_compiler_verification_2026-12-27.md`)
- Severity: P3
- Source: the closed row `stage2_parse_shard_segv_named_type_find_2026-11-13`, sections "Native-only risks" and "Memory"

`project_public_summary_v1` takes the parser pools with `flat_pool_state_take()` and puts them back with
`flat_pool_state_install()`. This stopped the crash of that row. Three points were left open there.

## 1. Memory: not measured

Each call allocates about 70 empty pool owners, a snapshot struct, and the spans and types of the summary parse.
Nothing frees them. The estimate is under 10 KB for each file, so up to 30 MB for 3134 files. The main driver calls
the same function (`module_artifacts_v1.spl`, `semantic_cache_manager_v1.spl`), so this is not limited to parse shards.

To measure: build two closures of different size with a Stage 2, the default route and a fresh cache, and record the
peak RSS of the process that parses, once as it is and once with a test build that skips the summary projection (no switch exists for
that). The limit of 10 KB for each file is the estimate above. If the growth is more, record the cause and the severity.

## 2. Native code of take and install: ran, not inspected

Before the fix these functions had never run natively in production. On 2026-12-23 the parse step passed in 10 debug runs
of Stage 2 `12300caf1aed` without a crash (`doc/08_tracking/evidence/vpclean_l8b_2026-12-23.md`). In one of them the 533
files got 533 `_tldr` companions, the path that crashed before. No one has compared the restored pools with the originals in native code.

## 3. Dead owner words: not inspected

In a parse shard, `take` copies owner words of reclaimed arrays into the struct and `install` writes them back. This is
safe only if a native field store never reads through the stored value. `rt_object_field_set` is a plain store. The stores
that Stage 2 writes inline were not inspected. The 10 runs give no sign of a fault, which is not a proof.
