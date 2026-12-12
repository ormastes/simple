# Interpret SMF cache never admits a row written by a default writer

**Filed:** 2026-12-12 (follow-up to the #16067 review, item 2)
**Status:** open — design decision needed (two candidate fixes ruled out below)
**Area:** compiler / driver / SMF cache (`80.driver/driver_api_interpret.spl`)

## Summary

`smf_cached_admit_path` (the admission half of `try_load_smf_cached`) never
admits a row produced by either real writer in its default configuration, so
`interpret_file` / `interpret_script_file` always fall back to a full interpret.
The build-config gate added by #16067 is **not** the cause: a watcher-default
row matches the interpret run defaults on every compared field. The row dies at
a different gate for each writer. Read from code at `1a5fa99a77a`; not executed
end to end (see "Why not run").

| writer | where the row goes | first failing gate |
|---|---|---|
| AOT `OutputFormat.Both` (`driver_aot_pipeline.spl` `emit_both_smf_half_v1` -> `smf_record_manifest_row_v1`) | SMF at `source_to_cache_path(src, native_build_cache_dir(), ".smf")`; `update_smf_manifest_entry` writes the manifest **beside the SMF** (`smf_manifest_path_for_smf`), i.e. `<machine_cache_root>/native-build/v1/manifest.sdn` | **manifest location**: the reader opens only `build/smf/manifest.sdn` (`driver_api_interpret.spl` `smf_cached_admit_path`), so the row is never seen unless `SIMPLE_NATIVE_BUILD_CACHE_DIR=build/smf` |
| watcher daemon (`src/app/watch/watcher_daemon.spl` `generate_smf`, config `watcher_config_default()`, `smf_dir: build/smf`) | `build/smf/manifest.sdn` (correct file) | **unit identity**: `watcher_config_default()` leaves `native_target = ""`; `smf_unit_identity_bytes_v1` returns `[]` for an empty triple (`driver_aot_smf_output.spl`), so the SMF carries no identity record and `smf_cached_unit_identity_admit` returns `Ok(false)` -> miss |

Build-config gate vs watcher default (`watcher_types.spl` `watcher_config_default`
vs `driver_core_compile_options_default`): backend `auto` (run `auto` = no
constraint), opt_level row 0 / run `None` (accept any), release false/false,
debug_info true/true, gc_off false/false, profile `dev`/`dev`, families `[]`/`[]`
— all match. Evidence the cache has not been populated by a product writer: the
main checkout's `build/smf/manifest.sdn` (2026-11-29) holds only `rbload_*`
rows written by `rb_load_cached_admission_spec`.

**Measured (seed, 2026-12-12, `MemoryMax=6G`):** a throwaway spec took every
row field from `watcher_request_for_config(src, Smf, watcher_config_default())`,
the SMF path from `source_to_cache_path(src, config.smf_dir, ".smf")` and the
identity from `smf_unit_identity_bytes_v1(SRC, req.native_target, ...)` (SMF
header hash and deps hand-set, since a real compile cannot run — below), wrote
the row with `update_smf_manifest_entry`, and called `smf_cached_admit_path`:
`target='' verdict=MISS` (a miss, not a refusal: the manifest-row gate and iface
verdict pass). The same spec with `config.native_target =
"x86_64-unknown-linux-gnu"` printed `ADMIT build/smf/...smf`, so the unit
identity gate is the only blocker on the watcher path.

Also: `watcher_daemon_start` has no caller anywhere in `src/` (only its
definition in `src/app/watch/watcher_daemon.spl`), and it snapshots only `src/`,
so no shipped entry point currently runs the watcher writer at all.

## Candidate fixes ruled out

1. **Host triple in `watcher_config_default().native_target`.** It flows into
   `CompileOptions.native_target` and the compile-options hash for every
   watcher SMF build — a compile-behaviour change that cannot be executed on
   the current seed (below).
2. **Resolve `"" -> host` only in the daemon's `generate_smf`.** The client
   (`watcher_client.spl` `request_smf`) validates the returned SMF against a
   hash computed from its own `config.native_target`, so client and daemon
   would disagree.
3. **Treat an empty triple as host for the identity record and the row's
   triple only.** `watcher_request_from_manifest_entry`
   (`watcher_daemon.spl`) copies `entry.native_target` into rebuild requests,
   so a host triple recorded in the row would leak back into compile options
   on the next change — the same problem as (1). It also reverses the
   documented decision in `smf_unit_identity_bytes_v1` ("No triple -> no
   record (unverifiable; loader treats it as a miss)").

For the AOT writer the open question is whether `OutputFormat.Both` is meant to
feed the interpret cache at all, or the reader should consult the native-build
cache manifest.

## Why not run

A real watcher-path compile under the seed
(`compile_to_smf_with_options` with `watcher_config_default()` on a two-line
source, `MemoryMax=6G`) fails before codegen with
`error[E1002]: function '_mutex_handle_or_abort' not found`, so the embedded
source hash and deps of a real compile were read from code only.

## Acceptance

A spec that derives the request from
`watcher_request_for_config(src, WatcherRequestKind.Smf, watcher_config_default())`,
the SMF path from `source_to_cache_path(src, config.smf_dir, ".smf")`, the
identity from `smf_unit_identity_bytes_v1(SRC, req.native_target, ...)` and the
row from `update_smf_manifest_entry` with the request's fields, then calls
`smf_cached_admit_path`, must return the SMF path (today: miss).
