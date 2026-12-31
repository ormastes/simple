# The weak copies in `runtime.c` do not step back in every kind of link

**Status:** OPEN (P3). The link of the web server build is right and has a check.

`rt_rsa_decrypt`, `rt_rsa_decrypt_with_len` (`runtime.c`) and `rt_wire_to_hex`, `rt_hex_to_wire` (`runtime_wire_hex.c`) are
weak on ELF, so that the functions of `runtime_tls_hosted.c` replace them. Which one a program gets depends on the link.
Measured on linux aarch64 with clang 23, `ld.lld` and `mold`:

| link | lld | mold |
|---|---|---|
| runtime objects, program, provider object, `-z muldefs` (the web server build) | real | real |
| the same with the runtime objects in an archive | real | real |
| program, one archive with the runtime first and the provider in it | **copy** | real |
| program, archive with the provider first | real | not measured |

In the third form nothing makes lld load the member with the real function: the weak copy has already answered the name.
The two linkers then make different programs from the same input. The third and fourth line are from the review of the
change; the others are from this branch. The RSA copy prints "OpenSSL not available" when it is called; the hex copies do
the same work as the real ones.

## Two more names of this kind

- **Fixed on ELF/Mach-O (2026-12-31, Lane 7):** `rt_byte_char` and `rt_random_i64` in `src/runtime/runtime.c` are now marked `SPL_RUNTIME_OWNER_TWIN` (`__attribute__((weak))` on ELF and Mach-O), matching `rt_rsa_decrypt` and `rt_rsa_decrypt_with_len`. `scripts/check/check-web-tls-hosted-abi-provider.shs` now verifies weak binding for all six symbols and links + runs `runtime_tls_hosted_selfcheck.c` **both without `-Wl,-z,muldefs` and with `-Wl,-z,muldefs`** under both `lld` and `mold` (PASS on linux_x86_64 clang-23; `scripts/check/check-runtime-bundle-duplicate-symbols.shs` PASS).

## Other object formats

COFF has no weak definition of this kind: both macros are empty there, and both definitions are strong. On Mach-O the
mark is set; no link was made.

## Check

`scripts/check/check-web-tls-hosted-abi-provider.shs` links the RSA self check in the form of the web server build (both with and without `-z muldefs`) with lld,
and with mold when it is there, and runs it. With strong copies it fails with both (exit 13 of the self check or duplicate-symbol error without muldefs).

## Open

- One owner for each of the six names (resolves single-archive lld ordering where an earlier weak member satisfies the symbol before a later archive provider). The default runtime could leave the TLS names out when the provider is linked; then no copy is needed.
- A link on Windows (COFF) and on macOS (Mach-O).
