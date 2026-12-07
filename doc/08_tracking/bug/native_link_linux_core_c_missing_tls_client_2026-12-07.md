# Linux core-C native link fails with 9 undefined `rt_tls_client_*` symbols

- **Date:** 2026-12-07
- **Status:** fixed (Linux: PR #15010; macOS/FreeBSD lists: follow-up in the
  same tracking lane)
- **Blocks:** any native build with `--runtime-bundle core-c-bootstrap` whose
  closure reaches the TLS stream client — first hit: `src/app/llm_caret/main.spl`
  (release/1.0.0 bootstrap peer rebuilds).

## Symptom

`simple native-build src/app/llm_caret/main.spl --runtime-bundle core-c-bootstrap`
on Linux compiled all 1379 modules and then failed the link:

```
ld.lld: error: undefined symbol: rt_tls_client_connect_address_with_sni_timeout
ld.lld: error: undefined symbol: rt_tls_client_read_timeout_checked
... (9 rt_tls_client_* symbols total)
```

The default dynload bundle linked fine because `libsimple_native_all.a`
contains the symbols; only the core-C bundle was affected. Red evidence:
p4rel lane log `peers/llm_caret.fix8.log` (2026-12-06).

## Root cause

`runtime_core_c_platform_sources_v1` in
`src/compiler/70.backend/backend/runtime_compiler.spl` listed
`runtime_https_openssl_core` only for Windows. The Linux core-C platform list
carried the async owners but not the TLS client owner, so no linked object
defined the `rt_tls_client_*` externs declared by
`src/lib/nogc_sync_mut/io/tls_stream_client.spl`. The macOS and FreeBSD lists
had the same gap; it was latent only because no macOS/FreeBSD core-C build of
a TLS-client program had been attempted.

## Fix

- `runtime_core_c_platform_sources_v1("linux")` adds
  `runtime_https_openssl_core` (PR #15010, commit `1b22ef38cc4`), and the same
  owner is now listed for `macos` and `freebsd`.
- `runtime_core_c_platform_link_flags_v1` + the LLVM link orchestrator append
  `-Wl,--as-needed -lssl -lcrypto -Wl,--no-as-needed` for host Linux and
  FreeBSD core-C/stage4-legacy links whose OpenSSL headers are present
  (`__has_include` mirror probe); macOS gets bare `-lssl -lcrypto` because
  Apple ld rejects `--as-needed`, and stock macOS has no OpenSSL headers so it
  compiles the owner's `-1/nil` stub and links nothing. No unconditional
  `-lssl` is added for any build — the SDL precedent
  (`doc/08_tracking/bug/linux_native_link_unconditional_lsdl2_2026-09-06.md`)
  is respected: hosts without OpenSSL headers compile the stub branch and
  link with zero TLS library dependencies.
- `runtime_https_openssl_core.c` defines `rt_tls_client_read_timeout_checked`
  (nil on failure, empty text on EOF, matching `net_tls.rs`) in both the
  OpenSSL and stub branches; `SIMPLE_CORE_HAS_OPENSSL` is now overridable.

## Tests

- Red: `runtime_source_list_completeness_spec.spl` pinned the Linux list
  without the TLS owner (PR #15010 red), and the llm_caret core-C link failed
  with the 9 undefined symbols (lane log above). A minimal probe
  (`use std.nogc_sync_mut.io.tls_stream_client.tls_stream_connect_address`
  from a 2-module closure) reproduced the undefined
  `rt_tls_client_connect_address_with_sni_timeout` link failure with a
  pre-fix Stage-4 compiler.
- Green: `runtime_source_list_completeness_spec.spl` 11/11 (Rust seed)
  covering the Linux/macOS/FreeBSD source lists and the header-gated link
  flags; the same probe links cleanly under
  `--runtime-bundle core-c-bootstrap` with the post-fix compiler run from
  source, and the produced binary reaches the TLS client at runtime
  (`tls-client-reached` on a refused 127.0.0.1 connect).

## Follow-up (not in this change)

macOS and FreeBSD links are covered by the pure-function specs only; no
macOS/FreeBSD host executed the real link in this lane. The full llm_caret
peer rebuild that exercises the wired path end-to-end runs in the p4rel lane.
