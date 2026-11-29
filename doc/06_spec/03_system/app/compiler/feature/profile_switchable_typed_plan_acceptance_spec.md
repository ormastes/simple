# Typed collection physical-plan acceptance

> For compiler maintainers who own the collection physical-plan lowering and the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Typed collection physical-plan acceptance

For compiler maintainers who own the collection physical-plan lowering and the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/profile_switchable_typed_plan_acceptance_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
For compiler maintainers who own the collection physical-plan lowering and the
profile bridge in `src/app/optimize/sprof_collection_profile.spl`. A profile
replay must reach the actual compiled representation and expose a receipt from
the lowering owner (REQ-PSC-005 guarded selection, REQ-PSC-008 cross-backend
proof). The Runtime-attributed explanation text is advisory. The explicit typed
explanation route consumes MIR, but does not yet bind its receipt to a native
artifact. The profile scenario deliberately fails MissingEvidence until the
production compiler emits a versioned typed site decision tied to the native
artifact.

## Operator workflow
Run `bin/simple test test/03_system/app/compiler/feature/profile_switchable_typed_plan_acceptance_spec.spl`.
The suite entry invokes `stage4_verify_candidate_provenance` once for the exact
executable, its `.provenance.env` and this source tree, and retains the accepted
hashes under `build/test-artifacts/stage4-source-admission-<pid>.txt`. The
literal scenario keeps its transcript under
`build/test-artifacts/compiler/literal-membership-<pid>.txt` and the profile
scenario under `build/test-artifacts/compiler/typed-physical-plan-<pid>.txt`.

## Compatibility and limitations
The runner needs `sh` on `PATH` (the Git POSIX shell on Windows) and an
admitted source-matched pure-Simple runtime; otherwise admission fails
MissingEvidence before compilation. The literal scenario uses the three-entry
duplicate-key fixture `test/fixtures/profile_switchable/typed_literal_membership_probe.spl`.
It requires Original at O0, zero budget or the malformed target `x86_64-madeup`,
and a consumed Linear MIR decision at O2 with a 512-byte scratch budget on the
explicit x86_64 Linux target. It does not bind the Linux explanation to the
host native artifact. The profile scenario ends with an explicit failure until
the artifact-bound physical-decision receipt exists, so the suite cannot be
reported as PASS.

Partial receipt publication: standalone native builds with an explicit
collection memory budget now have a `.collection-plan-receipt` publication
path. It binds current admitted module capsules, report digests, object
digests, the build request and the final artifact bytes. This is linked-input
MIR evidence, not proof of runtime equivalence, linker retention or
profile-driven selection. Zero-report builds are labeled `no-reported-plans`;
grouped publication remains unsupported. The integrity and ownership unit
cases are not executed here. The profile scenario still lacks its required
profile/site/epoch-to-executed-representation evidence and must not be marked
passing on the strength of this partial receipt.

Mutable link inputs: the October 4 source review found that the linker
consumes mutable object paths, so before/after digests do not prove which
bytes it read. Until owned immutable admitted inputs replace those paths, the
sidecar is diagnostic only. See
`doc/08_tracking/bug/collection_native_mutable_link_inputs_2026-10-04.md`.

## Verification guidance and troubleshooting
A literal-scenario failure means the O0, zero-budget or malformed-target guard
stopped forcing Original, the consumed decision lost its insertion-failure
fallback, or interpreted and native membership results diverged. A profile
failure with MissingEvidence is the known open gate; any other failure means
capture, admission or the native build broke before that point. Read the
retained transcript file first.

## Scenarios

### typed collection plan reaches executable storage

#### should honor literal plan guards and preserve native membership results

- Admit source-matched compiler and literal fixture
   - Expected: file_hash_sha256_or_shell(runtime) equals `typed_plan_suite_binary_digest`
   - Expected: file_hash_sha256_or_shell(runtime + ".provenance.env") equals `typed_plan_suite_provenance_digest`
- Require Original for O0 and exhausted memory budget
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: code equals `0)  # oracle: process exit code 0 is the POSIX success status of the explain ... (full value in folded executable source)`
- Compare interpreted and native logical membership
   - Expected: reference_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
   - Expected: build_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
   - Expected: native_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
   - Expected: native_out.trim() equals `reference_out.trim()`
   - Expected: file_hash_sha256_or_shell(source) equals `source_digest`
   - Expected: file_hash_sha256_or_shell(runtime) equals `typed_plan_suite_binary_digest`
   - Expected: file_hash_sha256_or_shell(runtime + ".provenance.env") equals `typed_plan_suite_provenance_digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 70 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-PSC-001 REQ-PSC-003 REQ-PSC-005 REQ-PSC-008
step("Admit source-matched compiler and literal fixture")
val runtime = typed_plan_suite_runtime
if runtime == "" or typed_plan_suite_binary_digest == "" or typed_plan_suite_provenance_digest == "":
    fail("MissingEvidence: literal acceptance requires a source-matched runtime")
    return
expect(file_hash_sha256_or_shell(runtime)).to_equal(typed_plan_suite_binary_digest)
expect(file_hash_sha256_or_shell(runtime + ".provenance.env")).to_equal(typed_plan_suite_provenance_digest)
val source = "test/fixtures/profile_switchable/typed_literal_membership_probe.spl"
val source_digest = file_hash_sha256_or_shell(source)
expect(source_digest != "").to_be(true)
expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
val evidence = "build/test-artifacts/compiler/literal-membership-{getpid()}.txt"
var transcript = "source={source}\nsource_sha256={source_digest}\n"

step("Require Original for O0 and exhausted memory budget")
for guard in [("O0", "512", "x86_64-unknown-linux-gnu"),
    ("O2", "0", "x86_64-unknown-linux-gnu"),
    ("O2", "512", "x86_64-unknown-linux-gnu"),
    ("O2", "512", "x86_64-madeup")]:
    val (out, err, code) = process_run_timeout(runtime, [
        "optimize", source, "--explain-collection-plan",
        "--collection-policy=moderate", "--collection-memory-budget=" + guard.1,
        "--target=" + guard.2, "--level=" + guard.0
    ], 120000)
    transcript = transcript + "explain_level={guard.0}\nbudget={guard.1}\ntarget={guard.2}\nexit={code}\n{out}\n{err}\n"
    expect(file_write(evidence, transcript)).to_be(true)
    expect(code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the explain command
    expect(out).to_contain("collection-plan-v1")
    if guard.0 == "O2" and guard.1 == "512" and guard.2 != "x86_64-madeup":
        expect(out).to_contain("selected=linear")
        expect(out).to_contain("typed_mir=consumed")
        expect(out).to_contain("fallback=original-on-materialization-failure")
    else:
        expect(out).to_contain("selected=original")
        expect(out).to_contain("typed_mir=original")
    if guard.2 == "x86_64-madeup":
        expect(out).to_contain("target.admitted=false")
        expect(out.contains("typed_mir=consumed")).to_be(false)

step("Compare interpreted and native logical membership")
val (reference_out, reference_err, reference_code) = process_run_timeout(runtime,
    ["run", source], 120000)
transcript = transcript + "reference_exit={reference_code}\n{reference_out}\n{reference_err}\n"
expect(file_write(evidence, transcript)).to_be(true)
expect(reference_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(reference_out).to_contain("COLLECTION_TYPED_LITERAL_MEMBERSHIP: PASS")
val binary = "build/literal-membership-{getpid()}.exe"
_ = file_delete(binary)
# Build for the actual host. The explicit Linux MIR explanation above
# is separate evidence, not an artifact-bound native decision receipt.
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary", "--entry-closure",
    "--entry", source, "--source", "src/lib", "--output", binary,
    "--opt-level=2", "--collection-policy=moderate", "--collection-memory-budget=512"
], 600000)
transcript = transcript + "build_exit={build_code}\n{build_out}\n{build_err}\n"
expect(file_write(evidence, transcript)).to_be(true)
expect(build_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(file_exists(binary)).to_be(true)
val (native_out, native_err, native_code) = process_run_timeout(binary, [], 120000)
transcript = transcript + "native_exit={native_code}\n{native_out}\n{native_err}\n"
expect(file_write(evidence, transcript)).to_be(true)
expect(native_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(native_out).to_contain("COLLECTION_TYPED_LITERAL_MEMBERSHIP: PASS")
expect(native_out.trim()).to_equal(reference_out.trim())
expect(file_hash_sha256_or_shell(source)).to_equal(source_digest)
expect(file_hash_sha256_or_shell(runtime)).to_equal(typed_plan_suite_binary_digest)
expect(file_hash_sha256_or_shell(runtime + ".provenance.env")).to_equal(typed_plan_suite_provenance_digest)
_ = file_delete(binary)
```

</details>

#### should bind an admitted exact-site choice to its lowered native representation

- Prepare attributed containers
- Capture workload profile
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: capture_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
- Admit profile for same site
- Compile and execute selected representation
   - Expected: build_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`
- Verify logical results and selection evidence
   - Expected: native_code equals `0)  # oracle: process exit code 0 is the POSIX success status of the producti... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 62 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-003 REQ-PSC-004 REQ-PSC-005 REQ-PSC-006 REQ-PSC-008
step("Prepare attributed containers")
val runtime = typed_plan_suite_runtime
if runtime == "" or typed_plan_suite_binary_digest == "" or
        typed_plan_suite_provenance_digest == "":
    fail("MissingEvidence: suite entry did not admit a source-matched Stage4 runtime")
    return
if file_hash_sha256_or_shell(runtime) != typed_plan_suite_binary_digest or
        file_hash_sha256_or_shell(runtime + ".provenance.env") !=
            typed_plan_suite_provenance_digest:
    fail("MissingEvidence: admitted Stage4 candidate changed during this suite")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
val profile = "build/typed-plan-{getpid()}.sprof"
val binary = "build/typed-plan-{getpid()}.exe"
val identity = sprof_source_module_identity(TYPED_PLAN_SOURCE)
expect(mkdir_p("build")).to_be(true)
_ = file_delete(profile)
_ = file_delete(binary)

step("Capture workload profile")
val (capture_out, capture_err, capture_code) = process_run_timeout(runtime, [
    "run", TYPED_PLAN_SOURCE,
    "--collection-profile-out=" + profile,
    "--collection-module=" + identity,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3"
], 300000)
expect(capture_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(file_exists(profile)).to_be(true)
expect(capture_out + capture_err).to_contain("COLLECTION_PROFILE_CLI: PASS")

step("Admit profile for same site")
step("Compile and execute selected representation")
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", TYPED_PLAN_SOURCE,
    "--source", "src/lib", "--output", binary,
    "--collection-profile=" + profile,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3"
], 600000)
expect(build_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(file_exists(binary)).to_be(true)
val (native_out, native_err, native_code) = process_run_timeout(binary, [], 120000)

step("Verify logical results and selection evidence")
expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
val evidence = "build/test-artifacts/compiler/typed-physical-plan-{getpid()}.txt"
expect(file_write(evidence, "source={TYPED_PLAN_SOURCE}\nmodule={identity}\n" +
    "capture_exit={capture_code}\ncapture_stdout:\n{capture_out}\n" +
    "capture_stderr:\n{capture_err}\nbuild_exit={build_code}\n" +
    "build_stdout:\n{build_out}\nbuild_stderr:\n{build_err}\n" +
    "native_exit={native_code}\nnative_stdout:\n{native_out}\n" +
    "native_stderr:\n{native_err}\n")).to_be(true)
expect(native_code).to_equal(0)  # oracle: process exit code 0 is the POSIX success status of the production command
expect(native_out + native_err).to_contain("COLLECTION_PROFILE_CLI: PASS")
_ = file_delete(binary)
_ = file_delete(profile)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
fail("MissingEvidence: production compile emitted no versioned physical decision receipt binding typed source/site, target, backend, workload, profile epoch, selected storage, and lowered MIR identity to this native artifact")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-008`
- `REQ-PSC-001`
- `REQ-PSC-003`
- `REQ-PSC-005`
- `REQ-PSC-004`
- `REQ-PSC-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ecfcc47162c676b798ae3f0ce0ce1aec22646efcdb2de6e19a347661635c7148`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ecfcc47162c676b798ae3f0ce0ce1aec22646efcdb2de6e19a347661635c7148`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ecfcc47162c676b798ae3f0ce0ce1aec22646efcdb2de6e19a347661635c7148`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 03_system/app/compiler/feature/profile_switchable_typed_plan_acceptance_spec.spl
mirror: doc/06_spec/03_system/app/compiler/feature/profile_switchable_typed_plan_acceptance_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/03_system/app/compiler/feature/profile_switchable_typed_plan_acceptance_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
