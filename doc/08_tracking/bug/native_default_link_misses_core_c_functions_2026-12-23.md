# A default native build has no `rt_time_now`, `rt_uuid_v4` and about 180 other runtime functions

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

## The two lists

Both are in `src/compiler/70.backend/backend/runtime_compiler.spl`:

- ordinary (default): `var sources` in `compile_runtime_objects`, line 1870
- core-C (`--runtime-bundle core-c-bootstrap`): `runtime_core_c_sources_v1`, line 1312

The reason in the comments is a name clash. `runtime.c` is in the ordinary list; the core-C list excludes it because
"its monolithic exports collide with runtime_native and the narrow core provider owners". Size, licence or an outside
library is not given as a reason.

## Size

Measured on linux aarch64 (clang, `nm`): functions that `src/lib/nogc_sync_mut` or `src/lib/common` declares, that no
object of the ordinary list defines, and that an object of the core-C list defines. There are 181. A first count of 192
came from a text search and was too high; `rt_hostname`, for example, is in `runtime.o`.

| File | Missing | Names that clash with the ordinary list | Can the file be added as it is? |
|---|---|---|---|
| `runtime_cache_host_authority_v1.c` | 57 | 0 | yes |
| `runtime_core_io_exports.c` | 13 (`rt_shell`, `rt_stdin_read`, `rt_term_write` and others) | 0 | yes |
| `runtime_core_host_services.c` | 35 (`rt_time_now`, `rt_uuid_v4`, `rt_package_*` and others) | 4 | no, four functions must move out first |
| `runtime_cranelift_bridge_stub.c` | 75 | 0 | it holds only traps for the bootstrap; the real functions are in Rust |
| `runtime_legacy_core.c` | 1 | 64 of 65 | no |

So 76 functions have a real reason to stay out: the 75 Cranelift traps and the one in `runtime_legacy_core.c`. For 35
the reason is four clashing names. For 70 no reason was found. None of the five files includes OpenSSL, SDL or SQLite
headers, and none needs a symbol that is outside the ordinary list and the C library. The three files with real
functions have together 75 KB of code; `runtime_core_host_services.c` also reserves 848 KB of zeroed memory.

Two of the 181 (`rt_cpu_count`, `rt_term_enable_ansi`) also have an implementation in Simple code; whether a default
build finds it was not tested.

Not checked: Windows, macOS, FreeBSD, and a link with the two clash-free files added.

## Done

`rt_process_exists` is now in `runtime_process.c`, which both links take. The gate also checks `io/process_ops.spl` by
default. `process_exists_native_spec.spl` builds without `--runtime-bundle`: with rc.78 it fails before the move and
passes after it.

## Missing

The choice between one list for both links and moving functions one by one is a design question. Until then a program
that needs one of them must be built with `--runtime-bundle core-c-bootstrap`.
