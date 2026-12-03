<!-- carbon-coordinator-coauthored -->
# Detail Design — Interpreter, Web, CLI & Module Loader Optimization

**Authors:** Carbon (Lane P-Loader) + Coordinator
**Plan:** `doc/03_plan/agent_tasks/interp_web_cli_loader_opt.md`
**Target Branch:** `release/1.0.0`

---

## 1. Overview

Startup, module resolution, lazy parsing, session caching, and interpreter hot-path execution previously paid repeated $O(N)$ / $O(N \cdot M)$ / $O(M^2)$ scans and allocations across module loading, unloading, and symbol dispatch. This design documents:
1. Complexity improvements implemented in **Lane P-Loader** (`src/compiler/10.frontend/core/interpreter/`).
2. Cross-lane **IC / Shape / Cache Invalidation Invariants** connecting **P-Loader**, **P-CLI-Interp**, and **P-Web-Interp** so unloading, reloading, or mutating modules never leaves stale inline caches, shape descriptors, or resolution entries.

---

## 2. Lane P-Loader Complexity Tables

Let:
- $N$: total loaded modules; $A_f$: aliases sharing physical file $f$ (typically $1$–$2$).
- $D$: total deferred module registrations; $I$: imported items per deferred module; $K_{c,s}$: deferred modules for `(caller, sym)` (typically $0$–$1$); $W_c$: wildcard deferrals for `caller`.
- $M$: active lazy-outline modules; $F_{\text{mod}}$: functions in one module; $S$: total span entries across all lazy modules; $B$: source byte length.
- $T$: total cached session entries across all modules; $P_{\text{mod}}$: resolved paths for one module.
- $C$: total registered `CompiledCallable` entries; $E_{\text{mod}}$: exports in one module.

### 2.1 `module_loader_core.spl`

| Operation | Before | After | Mechanism |
|---|---|---|---|
| `force_deferred_module(name, caller)` | $O(D)$ scan over `deferred_module_names` | $O(1)$ | `deferred_key_idx` keyed by length-prefixed `name.byte_len().to_text() + ":" + name + "\|" + caller` + `deferred_active[idx]` tombstone |
| `try_force_any_deferred_for(sym, caller)` | $O(D \cdot I)$ scan across all callers & items | $O(K_{c,s} + W_c)$ amortized $O(1)$ | Reverse indices `deferred_by_caller_sym` (keyed by `caller.byte_len().to_text() + ":" + caller + "\|" + sym`) and `deferred_wildcards_by_caller`, pruning inactive slots on traversal |
| `module_find_by_file_path(file_path)` | $O(1)$ on fresh hit, $O(N)$ fallback after unload | Strict $O(1)$ | `loaded_module_file_index` maintained cleanly (tombstoned to `-1` on unload, refreshed on reload) |
| `module_get_file_path(module_name)` | $O(1)$ dict hit, $O(N)$ fallback | Strict $O(1)$ | `loaded_name_to_idx` + `loaded_module_name_to_file` kept consistent across load and unload |
| `interp_unload_module(module_name)` | $O(N)$ full scan over `loaded_module_paths` | $O(A_f + \text{tracked\_items})$ in `module_loader_core` (delegates to `irt_unload_module` per alias) | `loaded_name_to_idx` + `loaded_file_to_idxs[file_path]` + `_deferred_deactivate_by_module` + `_clear_module_surface` |

### 2.2 `module_loader_resolve.spl`

| Operation | Before | After | Mechanism |
|---|---|---|---|
| `SIMPLE_LIB` lookup | `env_get_opt("SIMPLE_LIB")` syscall per uncached probe | 1 syscall per cache epoch | `_simple_lib_cached_ready` + `_simple_lib_cached`, cleared in `module_resolve_cache_reset()` |
| Directory listing & existence probes | Repeated `dir_exists` + `dir_list_or_empty` per `NN.dir` / transparent lookup | 1 listing per directory per cache epoch | `_dir_exists_cache`, `_dir_list_cache`, `_numbered_dir_cache`, `_segment_dirs_cache`, cleared on reset |
| `std.*` / `lib.*` family resolution | 10 sequential `file_exists` syscalls per miss | $O(1)$ miss (0 `file_exists` syscalls when top segment absent) / $O(\text{matching families})$ hit | Lazy `_lib_seg_to_families: Dict<text, [text]>` indexing `src/lib/<family>` top-level entries in canonical priority order, with full-list fallback if index root is absent/empty |

### 2.3 `module_loader_lazy.spl`

| Operation | Before | After | Mechanism |
|---|---|---|---|
| `lazy_release_module(module_name)` | $O(M + S)$ whole-dict rebuild across 7 dicts ($O(M^2 + M \cdot S)$ over $M$ releases) | $O(1) + O(F_{\text{mod}})$ amortized | Slot arena (`_lazy_path_to_slot`, `_lazy_slot_active`, `_lazy_free_slots`, `_lazy_slot_epochs`) + epoch-keyed span tombstones (`slot:epoch\|fn -> -1`), compacting only when dead spans $> 2048$ and $\ge 50\%$ |
| `_scan_source(source)` | `source.split("\n")` allocating full line array + all line strings, plus per-line `replace("\"\"\"", "")` | Single-pass $O(B)$ byte-offset scan (`byte_len()` / `byte_at(i) == 10`) | Zero-allocation byte scan for indentation, comments, triple quotes, and `@` attributes; `substring` called only on zero-indent declaration lines |
| `lazy_fn_slice(module_name, fn_name)` | `source.split("\n")` + array slice + join | Single-pass byte-offset scan up to `end_line` | Slices exact `[start_byte, end_byte)` range directly |
| `lazy_module_fn_names` / `decl_names` | `.join("\n")` on store + `.split("\n")` on read | $O(1)$ array reference | Stored per-slot in `_lazy_slot_fns` / `_lazy_slot_decls` |

### 2.4 `load_session_cache.spl` & `compiled_module_adapter.spl`

| Operation | Before | After | Mechanism |
|---|---|---|---|
| `_lsc_target_key(mod, file)` | Non-injective `mod + "\|" + file` (`("a\|b","c") == ("a","b\|c")`) | Injective `mod.byte_len().to_text() + ":" + mod + "\|" + file` | Length prefix pins exact split point |
| `lsc_invalidate_module(mod)` | $O(T)$ rebuild of up to 6 dicts | $O(1 + P_{\text{mod}})$ amortized | Per-module epoch (`_lsc_module_epoch`) + per-path freshness epoch (`_lsc_freshness_epoch`) + boolean tombstones; `_lsc_compact()` only when `_lsc_dead_entries > 512` and $\ge 50\%$ |
| `cmr_register` / `cmr_lookup` | $O(C)$ linear scan + $O(E_{\text{mod}}^2)$ string concat | $O(1)$ | `_cmr_name_idx` + `_cmr_active` + `_cmr_free_slots` + `_cmr_mod_export_lists` joined via `.join(",")` on read |
| `cmr_unload_module(mod)` | $O(C)$ linear scan + dict rebuild | $O(E_{\text{mod}})$ | `_cmr_mod_slots[mod]` slot reclamation onto `_cmr_free_slots` + `_cmr_mod_active[mod] = false` |

---

## 3. Cross-Lane IC / Shape / Cache Invalidation Invariants

### 3.1 Key Injectivity & Cross-Module Isolation

All composite cache keys joining variable-length identifiers (`module_name`, `caller_file`, `symbol_name`) MUST use injective length-prefixed encoding:
$$\text{key}(a, b) = \text{byte\_len}(a) \parallel \texttt{":"} \parallel a \parallel \texttt{"|"} \parallel b$$
This applies uniformly to:
- `module_loader_core.spl`: `deferred_module_key`, `deferred_caller_sym_key`
- `module_loader_resolve.spl`: `_interp_module_cache`, `_numbered_dir_cache`, `_segment_dirs_cache`
- `load_session_cache.spl`: `_lsc_target_key`, `_lsc_mod_path_epoch`

### 3.2 Unload & Epoch Invalidation Contract Across P-Loader, P-CLI-Interp, and P-Web-Interp

1. **Module Unload (`interp_unload_module`):**
   - P-Loader removes owned symbols via `irt_unload_module` (guarded by owning `decl_id`), clears `loaded_module_set[name] = false`, sets `loaded_name_to_idx[name] = -1`, tombstones `loaded_module_file_index[file_path] = -1`, deactivates deferred slots (`_deferred_deactivate_by_module`), and releases lazy slot metadata (`lazy_release_module`).
   - **P-CLI-Interp Invariant:** Any call-site Inline Cache (IC) or struct/class Shape cache in `eval_calls.spl` / `eval_access.spl` / `eval_tables.spl` MUST either:
     - Store the target `decl_id` / struct layout epoch and validate against `func_table` / `struct_table` version counters bumped on `interp_unload_module` and `irt_unload_module`, OR
     - Be invalidated whenever `func_table_remove_owned` / `struct_table_remove_owned` mutates ownership tables.
   - **P-Web-Interp Invariant:** Hot-reloaded or multi-page script sessions in P-Web-Interp that invoke `interp_unload_module` or `module_loader_init()` MUST pair module unload with `lsc_invalidate_module(mod)` / `cmr_unload_module(mod)` and reset frame/document script IC/Shape caches so freed AST `decl_id`s or `CompiledCallable` addresses are never dereferenced across page navigations.

2. **Lazy Materialization Equivalence:**
   - While `force_deferred_module` is executing `load_module(name, current_file)`, `is_deferred_module(name)` MUST remain `1` so `load_module_lazy` takes `_lazy_load_whole` rather than re-deferring.
   - Once `force_deferred_module` finishes, `deferred_active[idx]` becomes `false` and `deferred_name_active_count[name]` decrements so a subsequent `interp_unload_module(name)` + `load_module_lazy(name, caller)` cleanly re-defers into a fresh/reused slot.

3. **Resolver Epoch Coherence:**
   - `module_resolve_cache_reset()` resets ALL resolver caches simultaneously: `_interp_module_cache`, `_simple_lib_cached_ready`, `_dir_list_cache`, `_dir_exists_cache`, `_numbered_dir_cache`, `_segment_dirs_cache`, and `_lib_seg_to_families` / `_lib_family_index_ready`.
   - Callers creating new files or mutating `SIMPLE_LIB` in-process (e.g., unit tests, hot-reload watchers, P-Web-Interp virtual filesystem mounts) MUST call `module_resolve_cache_reset()`.

4. **Simple Runtime Data-Structure Invariants:**
   - **No `Dict.remove(k)` return assignment:** All three lanes use tombstones, active flags, or monotonic epochs instead of `d = d.remove(k)`.
   - **Direct owner mutation for nested collections:** Nested arrays (`[[T]]`) are mutated directly via `owner[idx].push(...)` or full slot replacement, never via un-written-back local copies.
   - **UTF-8 / Byte Unit Consistency:** Byte scans (`_scan_source`, `lazy_fn_slice`, length-prefixed keys) use `byte_len()` / `byte_at()` / `substring()` exclusively without `[ ]` indexing.
