# Pure LLVM archive builds declare symbols they also define

**Status:** OPEN (P2). Projected from the recorded tracker disposition.

The pure-Simple Stage 2 compiler pinned at `5fc67046a9b4` fails to build the pure `simple-core` archive from release source `66bd7010afa`. The compiler's LLVM output declares `rt_array_get` as an external function and then defines it in the same provider module. Clang rejects the IR before the archive is linked. This blocks native verification of the pure-Simple text ownership ABI in todo 1125.

## Reproduce

Use the retained Linux AArch64 Stage 2 binary. Its SHA-256 is `5283886b1a3527394376e614eb28b653854af8ae833e8537b6b8d590fdea0ce9`. Run from the release worktree.

```sh
SIMPLE_BINARY="$stage2" BUILD_DIR="$out/smoke" \
  SIMPLE_CORE_BUILD_DIR="$out/core" ARCHIVE_ONLY=1 \
  sh scripts/check/check-simple-core-runtime-smoke.shs
```

The script reports `archive_part_failed:core_array`. Its `core_array.log` identifies an `invalid redefinition of function 'rt_array_get'`. The retained IR begins with `declare i64 @rt_array_get(ptr, i64)` and also contains `define i64 @rt_array_get(i64 %l1, i64 %l2)`. The no-mangle archive path assigns the provider definition the same link name as the hard-coded external declaration. The Cranelift alternative was unqualified on that host.

The LLVM provider emitter needs to emit the local definition for a symbol it owns and keep declarations for external providers. Verify the canonical archive build, then run the text ownership smoke with the built archive.

## Source verification on Linux x86-64

The translator collects final provider names after processing exports and
global placement. The runtime prelude omits declarations for these exact
names. Ordinary mangled locals keep the external runtime declarations.
Signature discovery still runs before lowering calls.

Clang reproduced the invalid redefinition on the pre-fix x86-64 MIR fixture.
After the fix only the duplicate declaration disappeared. Clang emitted a
global rt_array_get definition for both x86-64 and AArch64. The AArch64
fixture uses the provider's two i64 arguments.

The source-level fixtures use the compiler-library interpreter. Keep this
issue open for the canonical archive and ownership smoke with a rebuilt
Stage 2. The retained local Stage 2 predates this emitter change.
