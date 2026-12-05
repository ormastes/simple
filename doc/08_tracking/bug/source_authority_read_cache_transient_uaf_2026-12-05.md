# Source-authority read cache dangles after a transient scope (Stage 2 SEGV)

- **Found:** 2026-12-05, bootstrap at `e92010afebf`: Stage 2 candidate frontend
  smoke `p2_add-build failed (raw rc=139)`.
- **Introduced by:** #14183 (`a421ca30e84`, source-authority read cache).
- **Severity:** use-after-free; every Stage 2 native-build of the compiler.

## Cause

`_source_authority_read_cache_v1` (`src/app/compiler_entrypoint/source_authority.spl`)
is a process-lifetime global. `_source_authority_cache_store_v1` refused to run
inside a transient scope, but `_source_authority_cache_lookup_v1` (LRU reorder /
inconsistent drop) and `_source_authority_cache_invalidate_stale_v1` rebound the
global to an array built inside the scope. `native_build_parse_closure_stage_end_v1`
-> `transient_scope_end` freed that array; the next lookup read freed memory:

```
#0 _source_authority_cache_entry_matches_v1  (ldr x0,[x20], x20=0)
#1 _source_authority_cache_lookup_v1
#2 compiler_source_authority_inventory_rows_v1
#3 compiler_source_authority_inventory_v1
#4 compiler_entry_closure_prepare_v1
#5 native_build_parse_closure_write_v1 -> ... run_bootstrap_native_build_coordinator
```

Confirmed with a gdb watchpoint on the array header (write from
`free_transient_objects` via `transient_scope_end`).

## Fix

`_source_authority_cache_mutable_v1()` (same predicate `store` uses). Inside a
scope, lookup only reads (returns the consistent match or `None`, no reorder or
drop) and invalidate is a no-op. Entries are only stored outside a scope, so the
in-scope read is of persistent memory. A stale entry left in place cannot match:
`entry_matches` compares revision, digests, generation and count.

## Evidence / limits

No interpreter spec can go red (the interpreter never frees transient arrays); the
evidence is the Stage 2 bootstrap rerun on the fixed tip.
