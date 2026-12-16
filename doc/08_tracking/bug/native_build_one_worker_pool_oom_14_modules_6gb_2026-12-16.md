# native-build one-worker pool is OOM-killed at the 6 GB cap on a 14-module closure

**Severity:** P1 (owner rule 2026-12-07: a build above 6 GB is a bug)
**Status:** open
**Found by:** seed MC/DC probe-closure lane, 2026-12-16
**Related:** `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`, `seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15`, `native_build_main_jit_demotion_keeps_coordinator_interpreted_2026-12-16`

## Observed

Seed `1b350d83ff4babb4` (release/1.0.0 bd08580), the site-J fixture under
`SIMPLE_MCDC_MODE=on` (closure 11 files, scope 14 units), 6 GB scope, before
the dedicated serial window: admission leaves one worker
(`[file-worker] workers=1`), the build takes the per-file pool
(`unit-dispatch total=14`) and the scope is OOM-killed (264 s, rc 143). The
tree is the interpreted coordinator (~2.6 GB) + the unit worker (~2.6 GB) +
the worker's compile child.

## Mitigation (not the fix)

A dedicated serial window (`DIRECT_FAST_PATH_SERIAL_MAX_MODULES_V1` = 16,
`direct_fast_path_window_max_v1`) routes a one-worker build with <= 16 dirty
units in process. Above 16 dirty units the one-worker pool is still taken and
this shape still exceeds 6 GB.

## Next steps

1. Make a one-worker pool cost no more than coordinator + one compile process:
   do not keep a separate unit-worker process resident beside its compile
   child, or release coordinator state before spawning.
2. Fix the coordinator JIT demotion (related record), which accounts for the
   ~2.6 GB the coordinator holds.
