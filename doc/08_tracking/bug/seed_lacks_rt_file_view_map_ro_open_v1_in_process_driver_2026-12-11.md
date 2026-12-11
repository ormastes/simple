# Deployed Rust seed lacks extern `rt_file_view_map_ro_open_v1`: every in-process driver run aborts (2026-12-11)

**Status:** open. **Severity:** P2. **Area:** seed / runtime deploy. **Host:** x86_64 Linux.

## Observation

Seed `bin/simple -> /home/yoon/dev/simple/bin/local/simple` (55,214,880 B,
built 2026-12-07 14:41, sha256:c51f041049ac5486). `strings` finds 0 occurrences of
`rt_file_view_map_ro_open_v1`. Seed source binds it at
`src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs:419`, added by
`6e62330f4a3` (2026-12-08), one day after the deploy.

Any spec that calls the pure-Simple driver in-process (`interpret_file`,
`try_load_smf_cached`, `compiler_driver_run_compile`) aborts with an
uncatchable interpreter error:

```
semantic: src/lib/nogc_sync_mut/io/read_only_file_view.spl:299:20: ...
unknown extern function: rt_file_view_map_ro_open_v1
```

The caller is the FPT1 frozen-provider bridge
(`src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl:1517/1566`). It has a
bounded-read fallback for a *returned* mapping error. On this seed the extern
call throws instead of returning, so the fallback never runs.

## Not caused by #16067

Release tip `fd1e1692036`. Calling `interpret_file` on a source with **no**
manifest row aborts the same way, so the cached-SMF path is not the trigger.
After #16067, cached-SMF admission can succeed: `rb_load_cached_admission_spec`
8/8 passes. Executing an admitted SMF then reaches this abort, just as a plain
interpret does.

The seed CLI (`bin/simple <file>` and `bin/simple run <file>`) never consults
`build/smf/manifest.sdn`: no `[interp] Loading pre-compiled SMF`, rc 0 on an
admitted row. No self-hosted `bin/release/<triple>/simple` is deployed here.
So no shipped CLI is affected.

## Unblock

Redeploy the seed from a tree containing `6e62330f4a3`. Alternatively, have
`read_only_file_view_map_ro_open_v1` detect an unbound extern and return
`mapping_failed`. This needs an extern-presence probe, and the deployed seed
has none.
