# The core-C runtime bundle omits `runtime_retained_private_credential_v1.c`

- **Date:** 2026-11-30
- **Status:** FIXED — `runtime_retained_private_credential_v1` is included in `runtime_core_c_sources_v1()` and `sources` (`src/compiler/70.backend/backend/runtime_compiler.spl:1315,1655`) and `runtime_source_list_parity_baseline.txt:179`; verified Stage-3 `native-build --runtime-bundle=core-c-bootstrap` link + run of all 6 `rt_retained_private_credential_*_v1` symbols, `test/01_unit/compiler/backend/runtime_source_list_completeness_spec.spl` (11/11 PASS), `test/01_unit/compiler/backend/core_c_runtime_owner_profile_spec.spl` (3/3 PASS), and `test/02_integration/compiler/backend/core_c_retained_private_credential_link_spec.spl` (3/3 PASS).
- **Area:** native runtime bundle `core-c-bootstrap` (`runtime_core_c_sources_v1`)
- **Blocks:** linking the full CLI against the core-C runtime alone

## Symptom (measured, P4 hand link, frozen tree `be698e8279c`)

Linking the full CLI (`src/app/cli/main.spl`) with the core-C objects from
P3a's `simple-rt-objcache` leaves six symbols undefined:

```
rt_retained_private_credential_open_v1
rt_retained_private_credential_state_v1
rt_retained_private_credential_error_v1
rt_retained_private_credential_read_v1
rt_retained_private_credential_publish_v1
rt_retained_private_credential_close_v1
```

They are declared `extern` in `src/lib/nogc_sync_mut/io/retained_file_abi.spl`.

## Cause

`src/runtime/runtime_retained_private_credential_v1.c` defines all six, but it
is not in `runtime_core_c_sources_v1()` or in the hosted source list
(`src/compiler/70.backend/backend/runtime_compiler.spl:1107-1114` and `:1386`
on `release/1.0.0` `17b53296691`; also absent in the frozen tree). The
source-list parity baseline records it as seed-only
(`scripts/check/runtime_source_list_parity_baseline.txt:178`).

## Lane workaround

In the hand link only, the file is compiled with clang, using the same flags
`runtime_compiler.spl` gives the core-C objects (`-c -fPIC -O2
-ffunction-sections -fdata-sections -std=gnu11 -DSIMPLE_RUNTIME_MEMORY_OWNER=1
-DSIMPLE_RUNTIME_TIMESTAMP_OWNER=1 -DSIMPLE_RUNTIME_NO_RUST_ARRAY_PACKING=1
-DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_DYNLOAD_OWNER=1
-DSIMPLE_RUNTIME_THREAD_CPU_COUNT_OWNER=1 -mno-outline-atomics`). The object
is added to the link. It defines the six symbols and needs only libc.

## Fix

Add `runtime_retained_private_credential_v1` to the core-C source list, and
drop its parity-baseline row.

## Package spool confirmation

The native Windows package spool probe reproduced the same six unresolved
symbols. Relinking its preserved object list with the tracked credential owner
allowed the real retained-file fixture to pass exact binary, digest, range, and
cleanup checks. The core-C and ordinary runtime source lists now include the
owner, with the parity roster recording `seed,simple`. A producer rebuilt from
these lists is still needed to qualify automatic linking.
