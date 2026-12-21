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

## Managed native ledger check

Use the managed adapter to exercise the release ledger with a file-to-object
BuildRunner job. It requires an admitted Linux x86_64 self-hosted CLI, its
matching BuildRunner and local worker template, the canonical inventory writer,
Node.js 20 or later, and the admitted LLVM/LLD tools and core-C runtime. Keep
the tool, runtime and producer admission records. The host needs the OpenSSL 3
development headers and shared libraries and a local filesystem that supports
exclusive file creation, durable file replacement and directory sync.

Stage the exact review commit in a private directory. Put the admitted CLI at
`tools/simple`. Keep the Node adapter, `scripts/check/git-input-verifier.cjs`
and `scripts/check/check-spipe-artifact-ledger.shs` at their tracked paths and
include the complete source and runtime closure.
List the staged files in the canonical BuildRunner `inputs.txt`, one regular
input per line, and use an empty `links.txt`. The adapter verifies the selected
inventory against Git and requires an entry-object recompilation receipt for
`src/app/spipe/main.spl`.

```sh
env -u NODE_OPTIONS -u NODE_PATH -u NODE_V8_COVERAGE \
  node "$staged_source/scripts/check/check-spipe-managed-host.cjs" qualify \
  --ledger-profile concurrence \
  --checkout "$checkout" --source-revision "$source_commit" \
  --compiler-sha "$compiler_sha256" \
  --stage "$staged_source" --work "$new_output" \
  --runner "$build_runner" --runner-sha "$runner_sha256" \
  --writer "$inventory_writer" --writer-sha "$writer_sha256" \
  --template "$local_worker_template" --template-sha "$template_sha256" \
  --memory-bytes "$approved_limit_bytes" \
  --tools "$native_tool_authority" --tools-sha "$tool_authority_sha256" \
  --runtime "$runtime_authority_root" --snapshot "$runtime_snapshot" \
  --snapshot-sha "$runtime_snapshot_sha256" \
  --readelf "$qualified_readelf" --readelf-sha "$readelf_sha256"
```

Use absolute paths and a new output directory. The canonical writer binds the
absolute Node executable and the adapter records its digest. Supply the trusted digests for
the provisioned inputs and keep the upstream admission records separately.
If a Whole Test Lanes resolver provided the CLI, pass its existing
`--resolution-receipt "$resolution_receipt"` to check the Linux target, source,
producer phase and CLI digest and record the receipt's digest. The upstream
workflow remains the admission authority. Preserve the OpenSSL header and
library identities with the host record. The adapter checks OpenSSL 3 ELF linkage and
runs the exact staged ledger gate against the verified host binary. The
current gate emits the same-key concurrence, path precondition and restart
verdict, which matches `--ledger-profile concurrence`. The default
`settlement` profile applies to earlier gates with the settlement, retry,
contention and malformed-ledger verdict. The execution record binds the
selected profile to the exact source and ledger gate hashes.

Retain the BuildRunner manifest, task receipts and host binary with
`host-ledger-result.sdn`, `ledger.stdout`, `ledger.stderr`, and `ledger.exit`. The
receipt records the observed host check outcome with `acceptance_credit: none`.
A passing host check requires exit 0 and the selected final PASS line.

## Managed native submodule dispatcher

The dispatcher check uses the same Linux BuildRunner inputs and Node executable
as the ledger check. Its source matches the release gitlink at `.spipe/spipe`,
the upstream SPipe PR #38 merge commit `e3f82e2c748fd87f07c7acdee194d5e66d500697`.
Keep the superproject sources and their Git provenance as above. Use a separate
SPipe checkout containing that commit and stage these four files from it under
`src/spipe-module/`, preserving their paths:

- `src/spipe_cli/main.spl`
- `src/spipe_cli/core.spl`
- `package.json`
- `test/integration/native_artifact_dispatch_test.js`

Add all four staged paths to `inputs.txt`. The adapter checks them against the
SPipe commit and checks the other selected Git inputs against the superproject
commit. Run the command above with `--role submodule-dispatcher` and
`--submodule-checkout "$spipe_checkout"`. Omit the host ledger profile and
readelf arguments. This build uses the SPipe entrypoint and the superproject's
runtime libraries.

The adapter runs the unchanged SPipe transport harness with the BuildRunner
output and verified SHA-256. The harness uses a Node host probe. Keep
`submodule-dispatcher-result.sdn`, `transport.stdout`, `transport.stderr`, and
`transport.exit` with the manifest, task receipt and dispatcher binary.
Passing execution requires exactly three passing transport cases and zero
skips. The receipt records both source revisions and `acceptance_credit: none`.
