# Windows two-module direct native-build warm cache regression

Executable scenario:
`test/02_integration/compiler/driver/native_build_direct_warm_cli_spec.spl`.

Requires an admitted source-matched Windows GNU full CLI and native test
runtime with the explicit child-environment process provider, Git Bash,
Git and the pinned toolchain. The fixture makes a private Git checkout
below the test build directory, binds the actual candidate executable via
SIMPLE_BINARY, supplies source-matched project/runtime roots and isolated
cache/storage, and runs the actual CLI. It is not a receipt or compiler
mock. The fixture deliberately uses the ordinary direct route, not strict,
specialized or worker/shard output.

## Scenario

1. Compile main plus one imported module from a cold source/cache. Require
   exit 0, actual executable output direct-warm-v1, no coordinator route
   marker, no restore marker, exactly one final artifact and SHA-256.
2. Delete the executable and verify its absence. Rebuild. Require the
   distinct direct-restore marker, identical executable SHA-256 and actual
   native output direct-warm-v1.
3. While the original v1 artifact is still intact, modify and commit the
   imported module in the private checkout, remove the output, require a
   miss and execute direct-warm-v2. A stale v1 restore fails the oracle.
4. Identify the new v2 artifact, remove the output, and prove a byte-
   identical warm v2 restore with actual native execution. Only then
   corrupt that confirmed current-source artifact, remove the output,
   and require a real compile miss followed by valid native v2 output.
5. Introduce syntactically invalid imported source. Two attempts must
   fail, leave no executable, emit no restore marker and add no artifact.
6. Submit an explicitly marked internal worker request. It must not
   compete for a direct final-artifact receipt or claim a direct hit.

The fixture does not silently skip failed builds, count zero assertions as
success, or substitute an existing output file for native execution. This
scenario is written but has not been executed against a rebuilt source-
matched producer; native qualification and matched latency/RSS are pending.
