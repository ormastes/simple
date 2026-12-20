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

## Managed language-reference acceptance

The standalone Linux helper above is a direct developer build. For the
language-reference J01/J02 acceptance run, use the managed host adapter with a
qualified self-hosted Simple CLI, its matching Linux BuildRunner and local worker
template, the canonical inventory writer, Python 3.11 or later, and an admitted
LLVM/LLD tool and core-C runtime authority. Use host OpenSSL 3 development
headers and shared libraries in their standard include and link locations.

Prepare a private staged source directory from the exact review commit. Put the
qualified compiler at `tools/simple`, the adapter at its tracked path, and both
SPipe artifact specs and their source and runtime closure at their tracked paths.
List all staged source, configuration and test files in the canonical
BuildRunner `inputs.txt`, one regular input per line. Use an empty `links.txt`.
Keep the original producer admission receipt. The adapter checks regular source
members against Git and binds the sources and compiler to the canonical job.
Provide the qualified runtime directory and existing tool and runtime authority
snapshots with their expected SHA-256 digests. Preserve the OpenSSL package
identities, both required header digests, and the canonical resolved
`libssl.so.3` and `libcrypto.so.3` path/digests in the host record. The ELF check
proves the import and link contract. Package and loaded-library provenance
require those separate host records.

From a checkout whose Git object store contains the review commit, run:

```sh
python3 scripts/check/check-spipe-managed-host.py qualify \
  --checkout "$checkout" --source-revision "$source_commit" \
  --compiler-sha "$qualified_compiler_sha256" \
  --stage "$staged_source" --work "$new_private_output" \
  --runner "$qualified_build_runner" --writer "$inventory_writer" \
  --template "$local_worker_template" --memory-bytes "$approved_limit_bytes" \
  --tools "$native_tool_authority" --tools-sha "$tool_authority_sha256" \
  --runtime "$runtime_authority_root" --snapshot "$runtime_snapshot" \
  --snapshot-sha "$runtime_snapshot_sha256" \
  --readelf "$qualified_readelf" --readelf-sha "$readelf_sha256"
```

Paths passed to the adapter are absolute. The output directory must be new.
The worker uses LLVM file-to-object compilation and requires an admitted
file-worker pool and a recompiled receipt for the SPipe entry object. It verifies
versioned OpenSSL 3 ELF imports and shared-library dependencies. This checks the
entry object's receipt and final verified binary, with complete unit diagnostics
retained in the BuildRunner state. The evidence covers the SPipe entry object and ELF linkage. The two SSpec commands use the same checked host via
`SPIPE_ARTIFACT_HOST`, native LLVM, and stub fallback disabled. Success requires
positive passing execution from both named files. Archive the BuildRunner
manifest, state and published binary, the two raw SSpec logs, host dependency
record, and `qualification.sdn`. These host tests cover the durable ledger.
The JavaScript transport in the SPipe submodule has its own test suite and
requires a separate publication or install receipt.
