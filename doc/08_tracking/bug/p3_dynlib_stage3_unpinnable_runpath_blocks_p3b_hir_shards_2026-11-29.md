# Phase 3 dynlib Stage 3 cannot be pinned: RUNPATH refused, so the P3b HIR shard pool falls back to serial in-process HIR

- Status: FIXED (2026-12-07; verified 38913107e91 private `$ORIGIN:$ORIGIN/lib` bundle memfd seal + `producer_digest`, adversarial C suite 46/46, dynamic ELF C suite 29/29, `dynlib_runpath_pin_repro_spec` 1/1, `worker_hir_dynlib_bundle_pin_prevention_spec` 2/2 PASS)
- Severity: P2 (perf/memory) for Phase 3 -> Phase 3 (P3b) and P4-from-P3a on Linux
- Found: 2026-11-29, p3p3 lane (`/home/yoon/dev/p3p3-lane-20261128`), aarch64 Linux
- Component: `src/runtime/runtime_process_owned.c` (`hal_pinnable_elf_fd` /
  `hal_elf64_loader_closure_ok`); `src/app/cli/worker_hir_owner_v1.spl`
  (`OwnedExecutablePin.pin(binary)`); Phase 3 wrapper default `--link-mode=dynlib`
- Related: `profile_hir_workers_linux_pin_rejects_dynamic_elf_2026-11-12.md`
  (admits system-loader dynamic images, refuses any `DT_RPATH`/`DT_RUNPATH`)

## Observation

P3a (`--compile-mode=shard --link-mode=dynlib`) is a thin executable with
`RUNPATH [$ORIGIN:$ORIGIN/lib]` and `DT_NEEDED libsimple-{app,compiler,compiler-common,std}.so`.
When P3a is the producer (P3b, P4), every HIR shard worker dies before
claiming a module:

```
[rt-pin] refused: image not admissible (size 2469864, limit 1073741824, or not an admissible executable ELF): .../build/phase3-a/simple
[hir-shard] owner=0/3@0 status=CRASH exit=-1 claimed=0 sealed=0 finished=false
[hir-shard] owner=0/3@0 reason: owned executable pin was rejected
[capsule-shard] HIR warm-up failed (exit=1 failed_modules=0 reason=); in-process build redoes HIR and reports it
```

The refusal is by design: under a memfd `fexecve`, `$ORIGIN` does not name
the build directory, so the libraries would not resolve, and `LD_*` is refused
for pinned launches. Stage 2 has no RUNPATH, which is why P3a's own HIR pool
worked. Parse shards and MIR shard spawns do not pin (`process_spawn_async`)
and are not affected.

## Impact (measured)

- P3b: serial in-process HIR for 1648 modules took about 19 min, then
  in-process MIR took about 2.5 h. The cgroup peaked at 40.9 GB.
- P4 (full CLI, 4225 HIR modules) from P3a: a single MIR shard worker ran the
  whole frontend and HIR in-process and held about 52 GB after HIR. It was
  OOM-killed at a 60G cgroup cap in its first MIR batch.

## Not available as a workaround

A one-binary P3a (pinnable) is refused by the compiler: `Error: exact Stage3
capsule requires bootstrap_main.spl or an explicit MIR-sharded dynload tool
entry` (`bootstrap_focused_native_build.spl:105`; `:108` requires `--mode
dynload`).

## Fix options (owner decision)

1. Allow a one-binary exact Stage 3 capsule, and use it for any P3a that a
   later phase self-hosts from.
2. Pin a dynlib image together with its private library directory (the
   "pinned manifest / mini-sysroot" follow-up named in the 2026-11-12 doc).
3. Let the HIR owner launch spawn unpinned for a producer whose digest the
   wrapper already admitted (`--p3a-sha256`). This weakens the pin guarantee.
