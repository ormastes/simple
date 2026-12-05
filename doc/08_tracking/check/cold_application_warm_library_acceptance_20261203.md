# Verify shared dependencies during cold application builds

The cross-language Hello fixture calls built-in print without explicit imports. Its Simple command gives native-build one source directory in a fresh project. The harness retains the runtime object cache between projects. A Simple library parse-cache hit for this fixture requires an observed implicit library module. A pre-existing cache object alone cannot establish that a compiler consumed it.

## Companion test for imported library code

1. Use an admitted self-hosted compiler and the normal native-build entry-closure command. Record the compiler SHA-256, backend, target, runtime bundle and dependency-cache roots.
2. Compile a warmup application importing a module whose function contributes to its output. Bind the shared parse CAS to a source authority in the existing file-hex format. Its root, authority path/digest and parser identity must correspond to the actual library checkout and compiler. Enable SIMPLE_SHARED_PARSE_CAS_TRACE for the companion so its verified cache witness accompanies the timing. Supply the compiler’s canonical Stage 3 or 4 provenance receipt.
3. Create a second project with fresh source, private local caches and no executable. Import the same module. Verify the warmup STORE and second build HIT identify the same library logical path, key and payload SHA-256. Verify the second executable prints its own application-specific output and that the build did not restore an exact application artifact.
4. Change the library function's result, regenerate the source authority and compile another fresh project. Verify its output reflects the edit and its library key differs from the original. A missing library hit, missing application output or stale result fails the corresponding case.
5. Measure the original Hello fixture separately with runtime cache-hit tracing enabled. Record individual fresh-project command durations and executable validation. Retain the measured runtime-object hit and exact compiler identity alongside the durations.

## Verification status

TODO: Run both fixtures on an admitted compiler. Record the library STORE/HIT pair and changed-library result before claiming Simple library reuse. Record the native Hello command duration before claiming the 500 ms target.

The relevant owners are src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl, scripts/bootstrap/lib/shared-parse-source-authority.shs and scripts/check/lib/cross_language_hello_build.py.
