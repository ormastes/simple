# Interpret SMF cache never admits a row written by a default writer

**Filed:** 2026-12-12 (follow-up to the #16067 review, item 2)
**Status:** admission fixed (2026-12-12, branch `work/sub4-smf-interp-cache-20261212`); product writer liveness OPEN — see "Resolution"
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

## Resolution (2026-12-12, Fable design: effective triple at the identity layer)

`""` is a REQUEST value meaning host; the SMF is packaged with `Target.host()`
regardless. `smf_effective_target_triple_v1` (`watcher/smf_manifest.spl`,
host = `toolchain_for_host(host_os(), host_arch()).triple`) is used by
`smf_unit_identity_bytes_v1` (writer) and `smf_cached_unit_identity_admit`
(reader, shared with hot swap). Rows, options hashes, watcher config and
rebuild requests keep `""`, so none of candidate fixes 1-3 applies. This
reverses the "no triple -> no record" decision: an unlabeled host artifact is
unverifiable on a shared cache.

- AOT question answered: `OutputFormat.Both` is NOT an interpret-cache writer.
  Its row stays beside the SMF under `native_build_cache_dir()`; the reader
  keeps opening only `build/smf/manifest.sdn`.
- One row writer: `smf_record_validated_row_v1` / `smf_generate_and_record_v1`
  (`watcher/watcher_client.spl`), called by `WatcherDaemon.generate_smf` and
  the inline fallback of `get_or_generate_smf` (which used to write the SMF
  and no row).
- Effects: every default-target SMF now carries a kind-3 identity record (bytes
  change, no schema change). A default SMF from another host left in
  `build/smf` now fails `simple run` with `SMF-E-UNIT-TRIPLE-MISMATCH`
  (`interpret_file` maps admission Err to RuntimeError) instead of missing;
  that is the existing policy for explicit triples. Legacy SMFs without a
  record still miss.
- Behaviour change in the native batch loader:
  `native_group_batch_identity_slot` (`99.loader/loader/smf_group_batch_load.spl:511`)
  used to return `Ok(None)` (not pinned) for a default-target native batch
  image, which carried no identity record. Such images now carry one, so they
  get a hot-swap slot admitted against their own decoded identity.
- Windows caveat: the host triple comes from `toolchain_for_host`, which maps a
  Windows host to `x86_64-pc-windows-msvc`. The default Windows lane is
  llvm-mingw (`x86_64-pc-windows-gnu`). A default SMF says `-msvc`, so a row or
  image naming the `-gnu` triple explicitly will not match it on Windows. No
  Windows run was made.
- `src/compiler/80.driver/smf_hooks.spl` deleted: no importer, and no
  `extern fn smf_get_or_generate` declaration in `.spl` or Rust; its 7-argument
  call to the 9-required `get_or_generate_smf` (backend `c`, debug_info false)
  could never produce an admissible row.

Spec (seed, `MemoryMax=6G`):
`test/01_unit/compiler/80.driver/smf_interpret_cache_default_writer_admit_spec.spl`
-- red before (default row MISS, foreign-triple row over a default image MISS
instead of refusal, empty-triple identity empty), 9/9 green after. The image is
hand-assembled; a real compile still fails on the seed (E1002).

**Still open (do not close on the spec):** no shipped entry point runs either
writer. The reader is live (`simple run` -> `run_commands.spl` ->
`interpret_file` / `interpret_script_file` -> `try_load_smf_cached`), but
`watcher_daemon_start` has no caller, and the lazy-loader regen
(`99.loader/loader/module_loader.spl` `moduleloader_load_validated` ->
`get_or_generate_smf`) has no caller either (only its `runtime/__init__.spl`
export). Also, `get_or_generate_smf` with a caller-supplied `output` outside
`build/smf` writes its row beside that SMF, where the interpret cache never
looks. Close when one traced product path writes a row that admits.
Tracked as todo 1213 (`doc/08_tracking/todo/todo_db.sdn`).

## 2026-12-12 re-check of the seed blocker (todo 1213)

Re-ran a real watcher-path compile on `origin/release/1.0.0` `20f157458ec`
with `bin/local/simple` (55214880 bytes, mtime 2026-12-07 14:41, sha256
prefix `c51f041049ac5486`, Rust seed `v1.0.0-rc.1`), `MemoryMax=8G`: a
throwaway spec under `build/test_tmp/` (not committed) called
`smf_generate_and_record_v1` with the fields of
`watcher_request_for_config(src, WatcherRequestKind.Smf, watcher_config_default())`
on a two-line `main`, then `smf_cached_admit_path`.

- `E1002 _mutex_handle_or_abort` no longer reproduces.
- The compile now fails at a different point, before any row is written:
  `semantic: src/lib/nogc_sync_mut/io/read_only_file_view.spl:299:20: unknown extern function: rt_file_view_map_ro_open_v1`
  (seed source registers it since `f159d0843f2`, 2026-12-09; this Dec 7 seed
  predates that). Admission was never reached.
- So todo 1213 stays blocked, now on that extern rather than E1002; a seed
  that registers `rt_file_view_map_ro_open_v1` is needed for a real compile.
  Even then, the exit (a shipped command that writes the row) still needs a
  product call site; none exists today.
