# A default native build has no `rt_tls_client_*`

- **Date:** 2026-12-30
- **Status:** open: changed in the source, a native link on Linux, macOS or FreeBSD was not run

`simple native-build` without `--runtime-bundle` stops at the link when the program reaches
`std.nogc_sync_mut.io.tls_stream_client`, for example through `http_client/bounded_transport_v1.spl`:

```
extern fn rt_tls_client_write_timeout is not in the runtime of this link; runtime_https_openssl_core.c has it, build with --runtime-bundle core-c-bootstrap
```

Seen with rc-1.0.0-rc.89 on Linux x86_64 (native specs of `ormastes/simple-caret-suite`, PR #93): `connect_address_with_sni_timeout`,
`write_timeout`, `read_bytes_timeout_checked` and `close`. The release tip is the same.

## Decision and change of 2026-12-30

The owner chose option 2: the default link takes the TLS functions, and a missing OpenSSL is a link error.

- When the link misses functions that `runtime_https_openssl_core.c` defines, the compiler compiles that file, adds
  `-lssl -lcrypto` and links again (`llvm_native_link_orchestrator.spl`). Only the linker knows that a call is live, so a
  program that imports a TLS module without a call needs no OpenSSL. A program with TLS links twice.
- The file is compiled with `SIMPLE_CORE_HAS_OPENSSL=1`. Without the headers, or without `-lssl`, the error names OpenSSL,
  the functions and the package to install.
- On Windows the file has no TLS. The error says that TLS is not available there yet.
- Not in this change: cross targets (the headers of the build
  machine do not fit), managed links with admitted tools, shared libraries, and OpenSSL outside the default search paths
  of clang, such as `/opt/homebrew`.
- The core-C bundle is unchanged: without headers it still links the stub that fails every connection.

Spec: `test/01_unit/compiler/backend/native_link_tls_owner_spec.spl` (the names from the linker output and the errors).

Not proven yet: the link itself. On macOS also check the provider manifest: it is written before the TLS object is added. The two TLS cases of
`test/02_integration/compiler/backend/default_runtime_functions_native_spec.spl` build one program with TLS and one without
on Linux; they need `SIMPLE_NATIVE_COMPILER` and OpenSSL. By hand: the first program without `libssl-dev` must stop with
the error.

## Cause

`runtime_https_openssl_core.c` is the only C owner. `src/runtime/runtime_c_sources.sdn` gives it to the core-C link only
(`runtime_core_c_platform_sources_v1`), and only that link gets `-lssl -lcrypto`
(`runtime_core_c_platform_link_flags_v1`, `llvm_native_link_orchestrator.spl:1072`). `check-link-profile-externs.shs` leaves
the file out on purpose, because it needs OpenSSL on the machine that links. 35 functions that `src/lib` declares are in
this file: 10 `rt_tls_client_*`, 12 `rt_tls_engine_*`, 9 `rt_tls_server_*` and 4 `rt_tls_*` queries.

## Options

1. **Put the file into the default list, with the flags of the core-C link.** Small. A program that uses TLS then needs
   `libssl` at run time; `--as-needed` keeps it away from the others. On a machine without the OpenSSL headers the program
   links with a stub, and every connection fails with -1 at run time instead of an error at the link.
2. **As 1, but keep the link error without headers.** Take the file only when the headers are there. The result of a
   build then depends on the machine, but no program gets a TLS client that cannot work.
3. **TLS written in Simple** (`src/lib/common/tls`) behind `tls_stream_client.spl`. No external library. Not a link fix:
   handshake, certificate checks and the trust store need their own review.
4. **Leave it.** Programs with TLS are built with `--runtime-bundle core-c-bootstrap`, as the message says. Then
   simple-caret-suite sets that option for its native specs.

Before this change only option 4 worked: `native_link_linux_core_c_missing_tls_client_2026-12-07.md` has a run of
the core-C link with a TLS client on Linux.
