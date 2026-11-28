# Phase 3 dynlib Stage 3 cannot be pinned: RUNPATH refused, so the P3b HIR shard pool falls back to serial in-process HIR

- Status: open (workaround applied in the lane; no source change)
- Severity: P2 (perf/memory) for Phase 3 -> Phase 3 (P3b). The default Phase 3
  link mode (`--link-mode=dynlib`) produces a P3a compiler that cannot drive
  its own HIR shard pool on Linux. HIR falls back to serial in-process work.
- Found: 2026-11-29, p3p3 lane (`/home/yoon/dev/p3p3-lane-20261128`), aarch64 Linux
- Component: `src/runtime/runtime_process_owned.c` (`hal_pinnable_elf_fd` /
  `hal_elf64_loader_closure_ok`), Phase 3 wrapper
  `scripts/bootstrap/build-phase3-phase4.sh` (`LINK_MODE` default `dynlib`),
  `src/app/cli/worker_hir_owner_v1.spl` (`OwnedExecutablePin.pin(binary)`)
- Related: `profile_hir_workers_linux_pin_rejects_dynamic_elf_2026-11-12.md`
  (decided to admit system-loader dynamic images but to refuse any
  `DT_RPATH`/`DT_RUNPATH`)

## Observation

P3a (Stage 2 -> Stage 3, `--compile-mode=shard --link-mode=dynlib`) passed:
`build/phase3-a/simple`, sha256 `480241e1fa8d2528ceb554e130fd9b7ca43289283101ad386eda24e2337b50c0`,
2,469,864 bytes, thin executable plus `lib/libsimple-{app,compiler,compiler-common,std}.so`.
`--version`, hello `native-build` + run, and a small self-checking program all pass.

P3b (the same wrapper, `--phase=p3b --p3a-bin=build/phase3-a/simple`) parses
fine (7 parse shards, all exit 0; parse shards spawn unpinned), then every HIR
shard dies before claiming a module:

```
[rt-pin] refused: image not admissible (size 2469864, limit 1073741824, or not an admissible executable ELF): .../build/phase3-a/simple
[hir-shard] owner=0/3@0 status=CRASH exit=-1 claimed=0 sealed=0 finished=false
[hir-shard] owner=0/3@0 reason: owned executable pin was rejected
...
[capsule-shard] HIR warm-up failed (exit=1 failed_modules=0 reason=); in-process build redoes HIR and reports it
```

Cause: the dynlib P3a carries `DT_RUNPATH [$ORIGIN:$ORIGIN/lib]`
(`readelf -d`). `hal_elf64_loader_closure_ok` refuses any `DT_RPATH` or
`DT_RUNPATH` by design. That is correct for the pin: under a memfd `fexecve`,
`$ORIGIN` does not name the build directory, so the libraries would not
resolve, and `LD_*` is refused for pinned launches. Stage 2 (`s2/simple`) has
no RUNPATH, which is why P3a's own HIR pool worked.

The build does not stop. The HIR pool is "warmup pool only", so the
coordinator redoes HIR serially in-process, which is how every Linux build ran
before the 2026-11-12 pin fix. The MIR shard and fork-root spawns do not pin
(`process_spawn_async`), so they are not affected. The cost is the lost HIR
parallelism, plus a coordinator that holds the whole uncached HIR heap. The
whole P3a cgroup peaked at 52.8 GB (`mem.log`). The P3b peak under the
fallback has not been measured yet.

The two features conflict: the dynlib link mode is the Phase 3 default, and
the HIR owner launch is pinned. No Phase 3 -> Phase 3 run with the default
link mode can use the HIR shard pool.

A one-binary P3a is not an available workaround either. The compiler refuses
it: `Error: exact Stage3 capsule requires bootstrap_main.spl or an explicit
MIR-sharded dynload tool entry` (`bootstrap_focused_native_build.spl:105`,
and `:108` requires `--mode dynload`). Stage 3 must be dynload, and a dynload
Stage 3 carries `$ORIGIN` RUNPATH.

## Current handling (lane-local, no source change)

P3b runs with the unchanged dynlib P3a and accepts the serial in-process HIR
fallback.

## Fix options (owner decision)

1. Allow a one-binary exact Stage 3 capsule, and use it for any P3a that a
   later phase will self-host from.
2. Pin a dynlib image together with its private library directory, which is
   the "pinned manifest / mini-sysroot" follow-up named in the 2026-11-12 doc.
3. Let the HIR owner launch spawn unpinned for a producer whose digest was
   already admitted by the wrapper (`--p3a-sha256`). This weakens the pin
   guarantee.
