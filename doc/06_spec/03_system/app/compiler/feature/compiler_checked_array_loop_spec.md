# Native checked-array loop acceptance

Executable spec: `test/03_system/app/compiler/feature/compiler_checked_array_loop_spec.spl`.

## Requirement boundary

Native indexing must check actual bounds; no unchecked access is allowed as an optimization shortcut. Valid typed byte workloads are comparable with Rust's checked indexing. Current Simple byte access intentionally normalizes valid negative relative indices and returns zero for invalid indices; this differs from Rust's panic policy. Do not change this established contract as part of a performance patch. Generic word-array indexing must trap on an invalid index.

The fixture exercises the normal user-visible indexing syntax, not a test-only check intrinsic.

| Scenario | Required result |
|---|---|
| Runtime empty, ASCII, and UTF-8 input | Exact signed sums 0, 65, 294, 364 |
| Loop grows receiver directly or via alias call | Actual new length observed, sum 6 |
| Loop replaces receiver | New receiver length observed, sum 1 |
| Byte one-past-end, extreme negative and positive | Checked zero sentinel, no diagnostic |
| Byte negative relative index | Last byte of nonempty input, zero for empty |
| Generic word one-past-end | Exit 1, no successful stdout, bounds diagnostic |
| Generic word index computed from input length | Index zero prints 11. Index −1 exits 1 with empty stdout and a bounds diagnostic. |
| Stale/missing/duplicate receipt fields | Fail acceptance preflight |
| Missing/unknown mode | Exit 2 without outputs |

## Build and evidence recipe

Use one admitted compiler and one fresh output directory per host and native backend. The existing minimal native-compile admission receipt must bind the compiler's actual path and SHA-256; do not generate a receipt from an unadmitted seed. Record exact target/backend, compiler build provenance, source revision and command output. Example on a Linux host from the source root:

```sh
export SIMPLE_CHECKED_ARRAY_COMPILER=/absolute/path/to/admitted/simple
export SIMPLE_CHECKED_ARRAY_COMPILER_SHA256="$(sha256sum "$SIMPLE_CHECKED_ARRAY_COMPILER" | cut -d' ' -f1)"
export SIMPLE_CHECKED_ARRAY_ADMISSION_RECEIPT=/absolute/path/to/admitted/compiler.receipt
export SIMPLE_CHECKED_ARRAY_BACKEND=llvm
export SIMPLE_CHECKED_ARRAY_TARGET=x86_64-unknown-linux-gnu
export SIMPLE_CHECKED_ARRAY_BIN_DIR=/absolute/new/acceptance-directory
export SIMPLE_CHECKED_ARRAY_BUILD_RECEIPT="$SIMPLE_CHECKED_ARRAY_BIN_DIR/build.receipt"
fixture=test/03_system/app/compiler/feature/fixtures/checked_array_loop.spl
artifact="$SIMPLE_CHECKED_ARRAY_BIN_DIR/checked_array_loop"
mkdir "$SIMPLE_CHECKED_ARRAY_BIN_DIR" || exit 1
test ! -e "$artifact" || exit 1
test ! -e "$SIMPLE_CHECKED_ARRAY_BUILD_RECEIPT" || exit 1
export SIMPLE_NO_BOOTSTRAP_DELEGATE=1 SIMPLE_NO_STUB_FALLBACK=1
"$SIMPLE_CHECKED_ARRAY_COMPILER" native-build "$fixture" --backend "$SIMPLE_CHECKED_ARRAY_BACKEND" --target "$SIMPLE_CHECKED_ARRAY_TARGET" --no-incremental --output "$artifact" >"$SIMPLE_CHECKED_ARRAY_BIN_DIR/build.log" 2>&1 || exit 1
test -s "$artifact" || exit 1
{
    printf 'schema=compiler-checked-array-build-v1\n'
    printf 'compiler_sha256=%s\n' "$SIMPLE_CHECKED_ARRAY_COMPILER_SHA256"
    printf 'fixture_path=%s\n' "$fixture"
    printf 'fixture_sha256=%s\n' "$(sha256sum "$fixture" | cut -d' ' -f1)"
    printf 'artifact_path=%s\n' "$artifact"
    printf 'artifact_sha256=%s\n' "$(sha256sum "$artifact" | cut -d' ' -f1)"
    printf 'backend=%s\n' "$SIMPLE_CHECKED_ARRAY_BACKEND"
    printf 'target=%s\n' "$SIMPLE_CHECKED_ARRAY_TARGET"
    printf 'native_build_exit=0\n'
} > "$SIMPLE_CHECKED_ARRAY_BUILD_RECEIPT"
"$SIMPLE_CHECKED_ARRAY_COMPILER" test test/03_system/app/compiler/feature/compiler_checked_array_loop_spec.spl --mode=interpreter
```

For Windows, use the native host target, a fresh slash-normalized absolute output directory and the actual .exe path in both build and receipt. Preserve exact stdout/stderr bytes, and compute hashes using the platform's equivalent SHA-256 collector. Run LLVM and Cranelift independently only where each backend is admitted. Do not claim cross-target qualification from relinking or from source checks.

The SSpec reuses the existing minimal compile admission owner, observes the compiler's actual version and hashes the executable, fixture and independently produced artifact. A build receipt is required, and each identity field must appear exactly once. The receipt is a trusted build evidence record, not a signature or substitute for admission.

## Current evidence boundary

The retained provisional Linux P1 producer executed six exact source-function positive controls with the project C runtime (including zero-trip, UTF-8, mutation and replacement), six typed-byte sentinel/relative/extreme checks, genuine generic one-past-end traps on nonempty and empty arrays, five exact receipt parser controls, and one native alias-growth control (callee mutation changes the caller loop length). This is a diagnostic, not current admitted compiler or backend qualification. Integrated process SSpec and source-matched native artifact qualification must use the current release compiler. The other session's uncommitted array-codegen files were not adopted, modified or merged.
