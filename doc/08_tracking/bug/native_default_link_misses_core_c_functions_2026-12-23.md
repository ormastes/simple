# A default native build has no `rt_hostname`, `rt_time_now` and about 190 other runtime functions

**Status:** OPEN (P2). `rt_process_exists` is repaired; the others are not.
**Date:** 2026-12-23

`native-build` without `--runtime-bundle` links the C files of the ordinary list in `runtime_compiler.spl`. The bundle
`core-c-bootstrap` links a longer list. A function that is only in the longer list stops a default build:

```
error: extern fn rt_process_exists is declared but not implemented anywhere
```

The function is implemented, in a file that this link does not take. The message is wrong too.

## Found with

A program that saves an `SdnDatabase` (rc.78, LLVM, linux aarch64). The file lock asks whether a process exists. The
default build failed after 20 minutes, at the link. With `--runtime-bundle core-c-bootstrap` it builds and is right.

## Size

`check-ordinary-runtime-extern-owners.shs` over all of `src/lib/nogc_sync_mut` and `src/lib/common`: 1251 declared
functions have no C owner in the ordinary list. Of these, 192 are in a file of the core-C list:

| File | Functions |
|---|---|
| `runtime_cranelift_bridge_stub.c` | 75 |
| `runtime_cache_host_authority_v1.c` | 57 |
| `runtime_core_host_services.c` | 37 (`rt_hostname`, `rt_time_now`, `rt_uuid_v4`, `rt_package_*`, `rt_cpu_count` and others) |
| `runtime_core_io_exports.c` | 20 |
| `runtime_legacy_core.c` | 3 |

The search reads names, so some of the 192 may have another owner in Simple code. The other 1059 were not looked at.

## Done

`rt_process_exists` is now in `runtime_process.c`, which both links take. The gate also checks `io/process_ops.spl` by
default. `process_exists_native_spec.spl` builds without `--runtime-bundle`: with rc.78 it fails before the move and
passes after it.

## Missing

A decision for the rest: one list for both links, or each function in a file that both take. Until then a program that
needs one of them must be built with `--runtime-bundle core-c-bootstrap`.
