# Simple native test binaries

Simple already provides compiled test execution through its own test runner.
When asked for test executables "like GoogleTest", use and repair that existing
feature. Do not introduce GoogleTest, another foreign framework, or a new test
registry merely because the requested workflow resembles one.

## Ordered native source roots

Use repeatable `--native-source PATH` or `--native-source=PATH` when a native
test requires configured provider overlays. The parser preserves up to five
existing directories in order and emits repeated native-build `--source`
arguments before the generated entry. Empty, missing, nonexistent, file-valued
or excessive roots refuse through argument validation. Root selection forces
Native execution, LLVM unless `--native-backend=cranelift` was selected, no
result cache reuse, actual-execution assertions and disabled unbound daemon or
session sharing. A pinned `SIMPLE_BINARY` producer is still required.

For Windows smux, from its matching checkout, the ordered source selection is:

```text
<admitted-runtime> test <spec> --native-backend=llvm --native-source src/providers/windows_native/lib --native-source src/app --native-source src/lib --native-source src/os --native-source src/compiler --keep-artifacts --verbose
```

Put the native provider overlay before base libraries. Explicit roots replace
default source selectors, so include every required namespace. Worker arguments
preserve root order; invocation receipts record the exact argv and a
length-framed ordered-root identity. Native artifact/cache names and resource
cohort identity include that selection, while the compiler's existing snapshot
and source-root cache authority remain authoritative. `SIMPLE_RUNTIME_PATH`
selects linked runtime libraries and does not select source overlays.

This contract is source-only pending qualified producer rebuilds and actual
LLVM/Cranelift execution. The regression spec is
`test/01_unit/lib/nogc_sync_mut/test_runner/native_source_roots_spec.spl`; its
authored manual explicitly records TEST_BLOCKED. Do not infer native provider
execution from parsed flags or generated compiler arguments.

## Parallel progress and resume

Parallel runs write invocation-owned checkpoint and receipt files before QEMU
admission. A terminal run retires only its own files; an interrupted run leaves
them as diagnostic evidence. These files do not establish reusable test credit.

`--parallel --resume` refuses with `PARALLEL_RESUME_UNSUPPORTED`. Start a fresh
parallel run without `--resume`. Sequential resume remains supported for genuine
sequential checkpoints, but refuses a legacy global checkpoint whose reason is
`parallel-normal-complete` with `UNBOUND_PARALLEL_CHECKPOINT`, preserving its
bytes for inspection. Run without `--resume` to execute the selected tests anew.

## Build and run with the existing feature

Implement and qualify features with an admitted Phase 2 compiler before Phase 3
is available. Record the producer hash and actual compile/run results; a directory
named `stage3` does not establish compiler generation. Phase 3 self-rebuild is a
separate acceptance criterion, not a prerequisite for focused feature checks.
Production-owner native fixtures can diagnose behavior while repairing the full
SSpec route, but their assertions do not count as executed SSpec scenarios.

Use a source-matched self-hosted full CLI or standalone test runner and pin the
Phase 2 producer. The explicit AOT switches are `--native-backend=llvm` and
`--native-backend=cranelift`. `--mode=native` or `--mode=binary` alone is not proof
of machine-code execution: the ordinary Native path can build an SMF artifact.

Example PowerShell invocation (replace paths with the actual phase artifacts):

```powershell
$env:SIMPLE_BINARY = 'C:/path/to/phase2/simple.exe'
$env:SIMPLE_BIN = $env:SIMPLE_BINARY
$env:SIMPLE_NATIVE_BUILD_THREADS = '40'
$env:SIMPLE_NO_STUB_FALLBACK = '1'
$env:SIMPLE_NO_BOOTSTRAP_DELEGATE = '1'
$runner = 'C:/path/to/phase2/simple_test_runner.exe'
& $runner 'test/01_unit/compiler' --native-backend=llvm --unstable --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts --verbose --format text
```

Run from the matching source root. If the producer requires an external runtime
bundle, set `SIMPLE_RUNTIME_PATH` to the actual receipt-bound runtime directory.
Use `--native-backend=cranelift` for the other backend and separate writable run
directories/caches. With the full CLI, insert `test` before the suite argument.
Forty is the compiler worker count; `--sequential` keeps spec processes from
each launching another uncontrolled forty-worker pool.

The maintained bootstrap wrapper is
[`run-native-aot-suite.shs`](../../../../scripts/bootstrap/run-native-aot-suite.shs).
It takes ten positional arguments: source root, backend, compiler path, compiler
SHA-256, runner path, suite path, private run directory, compiler threads,
runtime path (or `-`), and runtime identity. Its caller validates the phase
artifact receipts. It preserves the log and checks native AOT evidence.

The runner preprocesses each spec with Simple's existing result-bearing
wrapper, invokes `native-build`, runs the resulting executable directly and
collects its result. Explicit AOT errors remain errors; they are not replaced
with a successful interpreter run. `--keep-artifacts` retains generated test
artifacts, and `--verbose` records their paths and exact compiler invocation.

JSON test output is retired. The supported text format retains native build
and case results; `--sdn` additionally requires the scoped-environment V4
process owner and its capability checks. An SDN provider refusal is an
infrastructure failure, not an executed or passing test.

## Listing and counts

The runner's existing `--list` calls `list_tests_static`: this is source
discovery, not a query of the compiled executable's registered cases. Do not
report that result as a binary-owned test count. Likewise, source-file and
compiler-module counts are not executed case counts.

For a request to query each executable before running it, inspect that generated
binary's actual CLI and test entry. Use its supported list/count facility if
present; do not invent `--list-json`, `--gtest_list_tests`, or another flag.
The per-spec AOT path inspected here does not by itself prove a whole-subsystem
aggregate entry or a compiled listing command. Locate and repair the existing
entry/feature before proposing replacement infrastructure; unresolved listing
or aggregation is an explicit verification gap, not proof the feature is absent.

The Windows Phase 2 target matrix is six products: interpreter, loader and
compiler tests for each of LLVM and Cranelift. Keep discovered cases, built
executables, executed cases, PASS, FAIL, SKIP and BLOCKED separate for each row.
Compiler coverage includes core/HIR/MIR. A file-level build failure means its
cases were not executed; it is not a count of failed test assertions.

The provisional Phase 3/4 diagnostic schedule runs three native suite tasks
per backend after its independent Phase 4 binary builds have been attempted;
the full CLI and test runner must be available. This exposes independent build
failures before starting potentially long suites. The schedule verifies
their original manager manifests, receipts and hashes before and after each
task. `compiler-subsystem-test-inventory.shs` supplies all unit, integration and
system files owned by compiler, interpreter or loader, including sibling
compiler core/shared roots. Each file uses the existing native AOT wrapper with
40 compiler workers when the phase was configured for 40 threads. The two
backend lanes remain parallel; files within a lane run sequentially.

Results live under `phase4/native-tests/<backend>/<subsystem>/`. `results.tsv`
records each file's status, exit code and verified passing assertion count;
failed files retain `UNKNOWN` counts and their original logs. All independent
files continue after a failure. Empty or unavailable inventories are blocked.
Inventory hashes are checked before and after execution. `limitations.txt`
keeps aggregate executable and binary-owned listing support unverified: six
suite tasks are additional diagnostic coverage, not six aggregate binaries or
proof of 1000 executed cases. Provisional admission remains incomplete and
actual compiler/linker invocation provenance remains unproven.

## Continue an older live manager without rebuilding products

For a manager launched before suite scheduling was added, use the separate
`scripts/bootstrap/continue-provisional-native-tests-early.shs CONFIG_JSON REPORT_ROOT`.
The report root must be fresh and outside both the live artifact root and source
root. This mode needs the original full CLI and test-runner terminal task
receipts for each backend; it does not wait for unrelated module inventories.
It verifies the original compiled authority, source snapshot, runtime/tool pins,
builder image, Phase 3 hello lineage and each original builder receipt before
and after a suite. It pins only the completed journal rows, allowing the manager
to append unrelated outcomes. Missing or changed products remain blocked.

The caller records the original launcher values in JSON, without executing or
inventing a replacement receipt. Required keys are `root`, `source_root`,
`source_authority`, `source_authority_digest`, `runtime_snapshot`,
`runtime_snapshot_digest`, `original_source_snapshot`,
`original_source_snapshot_digest`, `tool_intent`, `tool_intent_digest`,
`authority_receipt`, `authority_digest`, `authority_program`,
`authority_image_receipt`, `image_receipt`, `builder_program`, `hello_receipt`,
`llvm_statuses`, `llvm_hashes`, `cranelift_statuses`, and `cranelift_hashes`.
The last four paths identify the actual private lane journals under the
recorded manager root. If discovering them, require exactly one matching lane
directory; missing or ambiguous selections are blocked, never guessed.

Both early lanes run at 40 compiler workers, with files sequential inside each
lane. The existing initialized SCV journal is reused with cold initialization
disabled; source/cursor admission remains enforced. No output is written into
the original manager root. Reports retain diagnostic-only, unproven tool
provenance and pending whole-run qualification labels.

After the old manager terminates, the alternative
`continue-provisional-native-tests.shs TERMINAL_JSON REPORT_ROOT <original verify-provisional-run arguments>`
requires its real terminal exit 3, matching producer SHA and the complete
original run verifier. It is an alternative suite invocation, not an automatic
rerun of already-passing early suites. Full run verification can instead be
performed read-only to qualify the preserved early evidence later. Neither
mode creates six aggregate binaries or infers binary-owned test counts.

## Repair and evidence

Applications and system scenarios should use stable `std` module imports.
Select GC/no-GC and sync/async implementations through project/build
configuration and composition. Explicit family imports belong in provider
implementation boundaries and tests that intentionally target that family.
When a selected facade omits an API or pulls in an unrelated dispatch owner,
repair that facade so applications can keep their public imports.

Continue independent files and suites after failures using the existing
`--unstable` route. Preserve nonzero results, failed logs and compatible caches;
fix shared compiler/runner/loader causes in parallel. A backend label or
`--mode=dynload` flag is not proof of a dynamically loaded backend provider.
Keep producer/runtime/provider evidence separate from test outcome evidence.

This guide records source-confirmed commands. It does not assert that the six
Windows Phase 2 test products have compiled or passed. Source trace and open
questions are in the [local research note](../../../01_research/local/simple_native_test_binary_workflow_2026-10-03.md).
