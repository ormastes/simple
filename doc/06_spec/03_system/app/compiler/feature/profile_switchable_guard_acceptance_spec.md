# Attributed collection guard acceptance

> For compiler and collection maintainers who own the attributed-container

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Attributed collection guard acceptance

For compiler and collection maintainers who own the attributed-container

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/profile_switchable_guard_acceptance_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
For compiler and collection maintainers who own the attributed-container
guards in `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`
and the adaptive set and map containers under
`src/lib/nogc_sync_mut/src/collections`. These scenarios drive the production
compiler on typed factories and execute real attributed containers (REQ-PSC-001
attribute selection, REQ-PSC-005 guarded selection). A factory diagnostic must
come from compilation, and an embedded-profile refusal must come from
container construction. Interpreter and native equivalence of an imported or
re-exported factory is pinned as well (REQ-PSC-002, REQ-PSC-008).

## Operator workflow
Run `bin/simple test test/03_system/app/compiler/feature/profile_switchable_guard_acceptance_spec.spl`.
The suite entry invokes the repository's `stage4_verify_candidate_provenance`
once against the exact executable, its `.provenance.env` and this source tree.
The verifier checks the current source revision, and each scenario rechecks the
candidate and receipt hashes. The accepted identity is retained under
`build/test-artifacts/stage4-source-admission-<pid>.txt`; every scenario also
keeps its command exit and output under `build/test-artifacts/compiler/`.

## Compatibility and limitations
The admitted pure-Simple compiler is required. The admission command needs `sh`
on the runner `PATH` (on Windows the Git POSIX shell is sufficient). A missing
shell, absent receipt or changed candidate bytes is MissingEvidence, not a
product behavior failure. Two contracts, typed-provenance refusal of an
annotated same-name class and alias admission, are expected red contracts until
the remaining item 7 implementation lands. No result is a recorded PASS until
SPipe runs on an admitted source-matched Stage 4 compiler.

## Verification guidance and troubleshooting
A failing factory scenario means the compiler accepted a wrong-family, generic
or scalar factory, or rejected a user-defined same-name wrapper that it should
leave alone. A parse error, import failure, timeout or unrelated compiler
failure does not satisfy a refusal scenario, so read the preserved evidence
file first. A failing embedded scenario means malformed measured feedback was
admitted under a forced hash or ordered policy, or that a profile from another
source module authorized a native build.

## Scenarios

### attributed collection production admission

#### should reject wrong-family, generic and scalar typed factories during compilation

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Factory results must match the attributed family (expected show, folded, detail, or skip)


- Prepare attributed containers
- Compile each incompatible typed factory
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Prepare attributed containers")
val runtime = admitted_guard_runtime()
step("Compile each incompatible typed factory")
expect_factory_refusal(runtime, WRONG_FAMILY,
    "attributed collection factory returns AdaptiveTextMap, expected AdaptiveTextSet",
    "text-family")
expect_factory_refusal(runtime, WRONG_GENERIC,
    "attributed collection factory returns AdaptiveSet, expected AdaptiveMap",
    "generic-family")
expect_factory_refusal(runtime, SCALAR_FACTORY,
    "attributed collection factory returns text, expected AdaptiveTextSet",
    "scalar")
```

</details>

#### should leave a user-defined same-name wrapper on its declared factory path

- Prepare attributed containers
   - Expected: check_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
- Compile and execute selected representation
- Verify logical results and selection evidence
   - Expected: run_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Prepare attributed containers")
val runtime = admitted_guard_runtime()
val (check_out, check_err, check_code) = process_run_timeout(
    runtime, ["check", USER_SAME_NAME], 120000)
expect(check_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
step("Compile and execute selected representation")
val (run_out, run_err, run_code) = process_run_timeout(
    runtime, ["run", USER_SAME_NAME], 120000)
step("Verify logical results and selection evidence")
expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
val evidence = "build/test-artifacts/compiler/same-name-factory-{getpid()}.txt"
expect(file_write(evidence, "check_exit={check_code}\ncheck_stdout:\n{check_out}\n" +
    "check_stderr:\n{check_err}\nrun_exit={run_code}\n" +
    "run_stdout:\n{run_out}\nrun_stderr:\n{run_err}\n")).to_be(true)
expect(run_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(run_out).to_contain("USER_SAME_NAME_FACTORY: PASS")
expect((check_out + check_err + run_out + run_err).contains(
    "attributed collection factory returns")).to_be(false)
```

</details>

#### should reject a user-defined same-name type as an attributed container

- Prepare attributed containers
- Compile the annotated custom class


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Prepare attributed containers")
val runtime = admitted_guard_runtime()
step("Compile the annotated custom class")
expect_factory_refusal(runtime, USER_SAME_NAME_ANNOTATED,
    "unsupported attributed container", "custom")
```

</details>

#### should preserve an official imported alias through interpreted and native execution

- Prepare attributed containers
- Compile and execute selected representation
   - Expected: interpreted_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
   - Expected: build_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
- Verify logical results and selection evidence
   - Expected: native_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-002 REQ-PSC-005 REQ-PSC-008
step("Prepare attributed containers")
val runtime = admitted_guard_runtime()
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Compile and execute selected representation")
val (interpreted_out, interpreted_err, interpreted_code) = process_run_timeout(
    runtime, ["run", ALIASED_FACTORY], 120000)
expect(interpreted_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(interpreted_out).to_contain("ALIASED_COLLECTION_FACTORY: PASS")
val binary = "build/aliased_collection_factory_{getpid()}.exe"
_ = file_delete(binary)
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", ALIASED_FACTORY,
    "--source", "src/lib", "--output", binary
], 600000)
expect(build_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(file_exists(binary)).to_be(true)
if file_exists(binary):
    val (native_out, native_err, native_code) = process_run_timeout(binary, [], 120000)
    step("Verify logical results and selection evidence")
    expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
    val evidence = "build/test-artifacts/compiler/aliased-factory-{getpid()}.txt"
    expect(file_write(evidence, "interpreter_exit={interpreted_code}\n" +
        "interpreter_stdout:\n{interpreted_out}\ninterpreter_stderr:\n{interpreted_err}\n" +
        "build_exit={build_code}\nbuild_stdout:\n{build_out}\nbuild_stderr:\n{build_err}\n" +
        "native_exit={native_code}\nnative_stdout:\n{native_out}\n" +
        "native_stderr:\n{native_err}\n")).to_be(true)
    expect(native_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
    expect(native_out).to_contain("ALIASED_COLLECTION_FACTORY: PASS")
    _ = file_delete(binary)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should preserve a re-exported typed factory through both execution engines

- Prepare attributed containers
- Compile and execute selected representation
   - Expected: interpreted_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
   - Expected: build_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
- Verify logical results and selection evidence
   - Expected: native_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-002 REQ-PSC-005 REQ-PSC-008
step("Prepare attributed containers")
val runtime = admitted_guard_runtime()
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Compile and execute selected representation")
val (interpreted_out, interpreted_err, interpreted_code) = process_run_timeout(
    runtime, ["run", REEXPORTED_FACTORY], 120000)
expect(interpreted_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(interpreted_out).to_contain("REEXPORTED_COLLECTION_FACTORY: PASS")
val binary = "build/reexported_collection_factory_{getpid()}.exe"
_ = file_delete(binary)
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", REEXPORTED_FACTORY,
    "--source", "src/lib", "--source", "test", "--output", binary
], 600000)
expect(build_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(file_exists(binary)).to_be(true)
if file_exists(binary):
    val (native_out, native_err, native_code) = process_run_timeout(binary, [], 120000)
    step("Verify logical results and selection evidence")
    expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
    val evidence = "build/test-artifacts/compiler/reexported-factory-{getpid()}.txt"
    expect(file_write(evidence, "interpreter_exit={interpreted_code}\n" +
        "interpreter_stdout:\n{interpreted_out}\ninterpreter_stderr:\n{interpreted_err}\n" +
        "build_exit={build_code}\nbuild_stdout:\n{build_out}\nbuild_stderr:\n{build_err}\n" +
        "native_exit={native_code}\nnative_stdout:\n{native_out}\n" +
        "native_stderr:\n{native_err}\n")).to_be(true)
    expect(native_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
    expect(native_out).to_contain("REEXPORTED_COLLECTION_FACTORY: PASS")
    _ = file_delete(binary)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should reject inconsistent counts and incomplete hash evidence under forced policy

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Embedded evidence is validated before forced storage (expected show, folded, detail, or skip)


- Prepare attributed containers
- Admit profile for the same site


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004 REQ-PSC-005
step("Prepare attributed containers")
val runtime = admitted_guard_runtime()
step("Admit profile for the same site")
expect_embedded_refusal(runtime, BAD_COUNTS,
    "UNREACHABLE_BAD_PROFILE_COUNTS", "counts")
expect_embedded_refusal(runtime, GENERIC_BAD_COUNTS,
    "UNREACHABLE_GENERIC_BAD_PROFILE_COUNTS", "generic-counts")
expect_embedded_refusal(runtime, INCOMPLETE_HASH,
    "UNREACHABLE_INCOMPLETE_HASH_PROFILE", "hash")
```

</details>

#### should refuse a captured profile when the native entry source changes

- Capture workload profile
   - Expected: capture_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
- Attempt to admit the captured profile for another source
- Verify logical results and selection evidence


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003 REQ-PSC-004 REQ-PSC-005
step("Capture workload profile")
val runtime = admitted_guard_runtime()
val profile = "build/source-mismatch-{getpid()}.sprof"
val binary = "build/source-mismatch-{getpid()}.exe"
val identity = sprof_source_module_identity(PROFILE_SOURCE)
expect(mkdir_p("build")).to_be(true)
_ = file_delete(profile)
_ = file_delete(binary)
val (capture_out, capture_err, capture_code) = process_run_timeout(runtime, [
    "run", PROFILE_SOURCE,
    "--collection-profile-out=" + profile,
    "--collection-module=" + identity,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3"
], 300000)
expect(capture_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(file_exists(profile)).to_be(true)
step("Attempt to admit the captured profile for another source")
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", OTHER_SOURCE,
    "--source", "src/lib", "--output", binary,
    "--collection-profile=" + profile,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3"
], 600000)
step("Verify logical results and selection evidence")
expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
val evidence = "build/test-artifacts/compiler/profile-source-mismatch-{getpid()}.txt"
expect(file_write(evidence, "capture_exit={capture_code}\n" +
    "capture_stdout:\n{capture_out}\ncapture_stderr:\n{capture_err}\n" +
    "build_exit={build_code}\nbuild_stdout:\n{build_out}\n" +
    "build_stderr:\n{build_err}\n")).to_be(true)
expect(build_code != 0).to_be(true)
expect(build_code != -1).to_be(true)
expect(build_out + build_err).to_contain(
    "collection profile was not admitted: incompatible")
expect(file_exists(binary)).to_be(false)
expect(file_delete(profile)).to_be(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-005`
- `REQ-PSC-008).`
- `REQ-PSC-001`
- `REQ-PSC-002`
- `REQ-PSC-008`
- `REQ-PSC-004`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f2aef8e92724d4f372b3fc0d8662ce9dcb812da9e3519f3d37382d3ab6714a1f`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f2aef8e92724d4f372b3fc0d8662ce9dcb812da9e3519f3d37382d3ab6714a1f`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f2aef8e92724d4f372b3fc0d8662ce9dcb812da9e3519f3d37382d3ab6714a1f`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 03_system/app/compiler/feature/profile_switchable_guard_acceptance_spec.spl
mirror: doc/06_spec/03_system/app/compiler/feature/profile_switchable_guard_acceptance_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/03_system/app/compiler/feature/profile_switchable_guard_acceptance_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
