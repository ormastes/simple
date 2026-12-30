# A default native build has no `rt_time_now`, `rt_uuid_v4` and about 180 other runtime functions

**Status:** VERIFICATION PENDING (P2). Every function that `src/` declares is in both links or stays out for a written reason (`check-link-profile-externs.shs`: `1833` checked, `77` baselined, `0` new, `0` stale), and the Rust seed list (`native_project/tools.rs:784,786`) now includes both `runtime_privdrop_v1.c` and `runtime_wire_hex.c`. Open: links on Windows, macOS and FreeBSD were not run (section Open).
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

`rt_process_exists` is in `runtime_process.c`, which both links take (`process_exists_native_spec.spl`).

The default list now also takes `runtime_core_io_exports.c`, `runtime_cache_host_authority_v1.c` and
`runtime_core_host_services.c`. The four names that clashed have one owner, `runtime_core_host_services.c`; the copies in
`runtime.c` and the two platform headers are gone. The copies were not all equal:

| function | difference | kept |
|---|---|---|
| `rt_hostname`, `rt_unix_socket_connect` | none | - |
| `rt_file_stat` | the `runtime.c` copy maps `/tmp` on Windows | with the mapping, so core-C has it now too |
| `rt_is_debug_mode_enabled` | the core-C copy always said false | the one with the flag, together with `rt_set_debug_mode`; core-C has both now |

When a function is only in the core-C link, the message now names the file and the option:
`extern fn X is not in the runtime of this link; FILE.c has it, build with --runtime-bundle core-c-bootstrap`.

`default_runtime_functions_native_spec.spl` builds one program per file without `--runtime-bundle`, and one for the moved
functions. rc.78 reads the list from the checkout, so it can show both sides: before, the first three stop at the link
(`rt_time_now`, `rt_shell`, `rt_cache_host_open_root_v1`); now all four build and print the right values.

`check-link-profile-externs.shs` compiles both lists and compares the functions that `src/` declares. A function in one
list only needs a line with a reason in `link_profile_externs_baseline.txt`: 1833 functions checked, 125 lines. 75 are the
Cranelift traps, 1 is in `runtime_legacy_core.c`, 49 are open (next section). It runs in the extended job.

Hello world with rc.78, linux aarch64: 25128 bytes before and after; 932 to 1076 KB resident in both. The three files have
no constructors. The key of the object cache contains the source list.

Compiled for Windows with the llvm-mingw headers: every file of the list compiles, without a new clash. Not compiled:
macOS, FreeBSD and Linux x86_64, because their headers are not on this host. The core-C link takes the same files there.

### The shared library of a project build

`aot_shared_library` in `driver_api_project_build.spl` compiled `runtime.c` alone, a third list. It takes the objects of the
default link now (`compile_runtime_objects`). The library was already broken before the five functions moved: `runtime.c`
needs `g_memtrack_enabled` of `runtime_memtrack.c`, so no program could load it. `shared_library_runtime_spec.spl` links
such a library and calls it from a C program; with the old list it stops at that symbol.

The first half of `aot_shared_library` was not run: it needs the C backend, which is a plugin
(`PLUG-E-NOTFOUND: non-host backend 'c'`). The function of the same name in `driver_public_shared.spl`, which the public
driver interface exports, calls `simple compile --native --shared`; rc.78 answers `Unknown option: --shared`.

### Older builders

rc.77 is the first version that reads the list from `src/runtime/runtime_c_sources.sdn`. rc.75 and rc.76 have a built-in
list without `runtime_core_host_services.c`; a default link by them misses the five functions. No lane does that:

- GitHub has no release before rc.78, so no workflow can download an older builder.
- `config/bootstrap/windows-msvc.sdn` still names rc.75 and rc.71 (both releases are gone), and that lane sets
  `core-c-bootstrap`. So do `bootstrap-from-scratch.sh`, `build-phase3-phase4.shs`, `build-next-phase-ci.shs`,
  `release.yml` (Windows), `platform-wide-rc.yml` (hello test) and `macos-arm64-p4-ci.yml`.
- The FreeBSD and riscv64 lanes build Stage 2 with the Rust seed of the same checkout. The seed never compiles `runtime.c`.

So there is no weak copy for them.

### SimpleOS

`runtime_legacy_core.c` defines `rt_set_debug_mode` and `rt_is_debug_mode_enabled` again under `__simpleos__`. That stays:
the three sysroot lists (`scripts/os/simpleos-sysroot-{aarch64,riscv64}.shs`, `src/os/port/llvm/sysroot.shs`) take
`runtime_legacy_core.c` and neither `runtime.c` nor `runtime_core_host_services.c`, so it is their only definition. No
baremetal list takes `runtime.c`; the kernels have their own stubs of the five names.

### The two groups that the check found

| Functions | Before | Now |
|---|---|---|
| 25 `rt_driver_*` | only core-C | `platform/async_driver.c` and the five system files are in the default list; each file is empty on another system |
| `rt_privcred_*`, `rt_privspawn_*` (18) | included by `runtime.c` | `runtime_privdrop_v1.c`, unchanged, compiled on its own in both links |
| `rt_base64url_encode`, `rt_set_macro_trace`, `rt_is_macro_trace_enabled` | `runtime.c` | `runtime_core_host_services.c` |
| `rt_wire_to_hex`, `rt_hex_to_wire` | `runtime.c` | `runtime_wire_hex.c`, in both links |
| `rt_rsa_decrypt` | `runtime.c` | stays there; it is a stub, see `rsa_decrypt_stub_returns_empty_text_2026-12-23.md` |

The bodies were moved unchanged. 77 functions are in one link only now: the 75 Cranelift traps, one of
`runtime_legacy_core.c`, and `rt_rsa_decrypt`.

- A default Linux build compiles the vendored liburing now, as the core-C build did.
- The hosted web server links `runtime_tls_hosted.c`, which has its own `rt_rsa_decrypt` and hex functions, behind the
  runtime objects. The first definition wins there, so the copies of the runtime won, the RSA stub too. They are weak
  now. Link maps of the runtime objects with that object: all of these names come from `runtime_tls_hosted.o`, with the
  default list, with the core-C list, and with the core-C objects as an archive. COFF has no such weak definition, so
  this is not solved for Windows. The whole web server was not built.
- `default_runtime_functions_native_spec.spl` builds a program for the driver and one for the moved functions, the second
  with both links. Before, with rc.78: the driver program and the core-C build stop at the link. Now all print the same
  values as the build that worked before.

## Open

- Resolved (verified in Lane C43): the Rust seed list (`src/compiler_rust/compiler/src/pipeline/native_project/tools.rs:784,786`) now includes both `runtime_privdrop_v1.c` and `runtime_wire_hex.c`.
- Not linked on Windows, macOS and FreeBSD. The changed files compile for Windows with the llvm-mingw headers.

The TLS functions of `runtime_https_openssl_core.c` need OpenSSL and are not in the check.
`runtime.c` and `runtime_native.c` still define about 70 functions twice; this change adds none.
