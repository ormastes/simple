# Native SPipe on Linux

Use a self-hosted `bin/simple` with LLVM support, a host C compiler, LLVM and
LLD, GNU coreutils, binutils, and the OpenSSL 3 runtime and development
headers. On Debian and Ubuntu the OpenSSL development package is `libssl-dev`.
Run from the repository root.

```sh
sh scripts/check/build-spipe-native.shs
build/spipe/spipe registry check
```

The ordinary runtime archive omits the hosted TLS client. The script builds
`src/runtime/runtime_https_openssl_core.c` with OpenSSL required and passes that
object and both shared libraries through `SIMPLE_LINK_OBJECTS`. It checks for
the OpenSSL 3 connection symbol before replacing the executable.

Set `SIMPLE_BIN`, `CC`, `SPIPE_OUTPUT`, `SPIPE_CACHE_DIR`, or `SPIPE_THREADS`
to override the compiler paths, destination, cache, or default eight workers.
The default cache is `build/spipe/cache`. The C compiler resolves
`libssl.so.3` and `libcrypto.so.3`. For separately staged dependencies, set
`CPATH` to the OpenSSL include roots, including the architecture-specific
directory if needed, and `SPIPE_LIBSSL` and `SPIPE_LIBCRYPTO` to the matching
shared library files. Provider paths must be free of colons because the
native linker uses them as separators.
