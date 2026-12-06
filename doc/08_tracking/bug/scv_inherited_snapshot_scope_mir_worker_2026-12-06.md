# SCV-E-ENTRY: sharded closure-less native-build of a test/ entry fails (inherited snapshot scope)

- **Date:** 2026-12-06
- **Status:** fix-implemented-verification-pending
- **Rows:** release/1.0.0 bootstrap TODO 894 (producer Hello without workaround), related 882/885/887
- **Repro (tip 3218affcdc0):** with `SIMPLE_HIR_SHARDING=1 SIMPLE_MIR_SHARDING=1`, run
  `simple native-build --mode one-binary --threads 1 --cache-dir <fresh> test/04_smoke/bootstrap_hello_world.spl -o hello`
  from a checkout root. Fails with
  `SCV-E-ENTRY: entry absent from frozen inventory` then
  `error: MIR shard pass recorded no module verdict (every MIR worker stopped before claiming a module)`.

## Symptom

The Stage-4 "P4-producer" Hello step of `scripts/bootstrap/build-phase3-phase4.shs`
inherits the shard environment and runs exactly the command above. Before #14562 it was
refused at HIR pool admission ("no closure request published"); #14562 fixed that, but the
build still fails one gate later, so the producer Hello still needs the lane workaround
(compile it unsharded).

## Root cause

1. MIR shard workers are spawned as `<bin> run src/app/cli/native_build_worker.spl <same argv> --mir-shard=i/N`
   (confirmed with `strace -f -e execve`).
2. The `run` entrypoint's own admission (`compiler_entrypoint_admit_v1`) acquires and
   **publishes** an SCV snapshot scoped to the worker script: default roots
   `src/app, src/lib, src/compiler, src/os, src/plugins` — a src-only snapshot.
3. The worker's in-process build freeze (`_nb_scv_freeze_v1`,
   `src/app/io/_CliCompile/native_build_closure.spl`) sees `SIMPLE_SCV_SNAPSHOT_ROOT` in
   its environment and takes the inherited branch, which opened the inherited snapshot
   **without checking that it covers the build entry**
   (`test/04_smoke/bootstrap_hello_world.spl`).
4. `_nb_scv_snapshot_path_v1(entry)` maps the entry into the src-only snapshot where the
   file was never materialized -> `SCV-E-ENTRY` -> worker exits 1 before claiming a module
   -> the fail-closed "no module verdict" abort.

Evidence: `build/scv/snapshots` shows only src-only revisions (count=21018) created by the
failing runs, while a snapshot planned by the older producer (pre-#14562 builder) contains
`src` + `test/04_smoke` (count=21125) including the entry file.

## Fix

`native_build_scv_inherited_snapshot_action_v1` (new, `native_build_snapshot_roots.spl`):
keep an inherited snapshot only when it maps the build entry and the mapped file exists;
otherwise re-acquire. `_nb_scv_freeze_v1` now probes coverage after opening the inherited
snapshot and falls through to the authenticated acquire (with
`SCV-W-INHERITED-SCOPE` notice) instead of failing closed. The acquire path is the same
git-backed authenticated admission used by top-level builds; fail-closed behavior for
corrupt/invalid inherited snapshots is unchanged.

## Tests

- `test/01_unit/app/io/_CliCompile/native_build_scv_inherited_scope_spec.spl` pins the
  decision policy (no inherited root / covered / unmapped / missing file).
- End-to-end: the repro command above passes under shard env with the fix (lane evidence,
  p4rel lane 2026-12-06).
