# Profile-switchable containers: captured workload reaches native storage

> Owned by the collection-planner and adaptive-collection maintainers. The spec

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Profile-switchable containers: captured workload reaches native storage

Owned by the collection-planner and adaptive-collection maintainers. The spec

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Owned by the collection-planner and adaptive-collection maintainers. The spec
pins the system-level contract of profile-switchable containers (acceptance
rows PSC-AC-001 through PSC-AC-008 of the system test plan, requirements
REQ-PSC-001 through REQ-PSC-008): source-attributed linear, hash and ordered
text and integer-key generic sets and maps behave identically through
interpretation and LLVM native execution, including initialized locals and
fields returned by typed factories. Unsupported ordered keys and embedded
profiles bound to another target fail on both engines. A forced ordered map
with matching embedded feedback keeps its value, while a forced hash map that
carries another site's feedback is refused. A valid synthetic profile with
paired hash collision samples is replayed into four auto container families,
and a captured workload is admitted for the same source, workload and target,
used by a native build for the hot sites, and a target mismatch leaves the
previous binary intact.

## Operator workflow
Set SIMPLE_QUALIFIED_RUNTIME to an admitted, source-matched pure-Simple
`simple` executable; the admission helper refuses a Rust bootstrap seed. Run
from the repository root with the LLVM native backend and `src/lib` available:
bin/simple test test/03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.spl
Each scenario sets SIMPLE_NO_STUB_FALLBACK=1 for its native builds and
restores the previous value. The probes are the fixtures under
test/fixtures/profile_switchable plus the CLI feedback and collision replay
probes under test/02_integration/compiler. Interpreter, build and native output
of the forced-profile scenario are retained under
build/test-artifacts/compiler/forced-prior-mismatch-<pid>.txt.

## Compatibility and limitations
The scenarios cover text and integer-key generic set and map semantics,
initial representation and profile replay on one native backend. The
forced-profile scenario calls production map constructors directly and does not
prove parser attribute-to-typed-factory lowering with embedded feedback. Other
key families, typed CollectionPlan-to-MIR substitution, all P6 operation
metrics, JIT and other native targets, and performance targets remain open in
the system test plan. No release PASS is implied until those gates run on an
admitted runner. The spec carries the in-development tag and is expected to
fail until a qualified runtime is available.

## Verification guidance and troubleshooting
A missing qualified runtime is an infrastructure failure, never a skip or a
pass. A capture or explain failure points to source identity, profile
validation, parser site mapping or target matching. A native build or
execution failure points to profile embedding, compiler lowering or
backend-runtime parity; the forced-profile scenario needs a successful native
build followed by the expected nonzero child exit, so a failed build does not
satisfy it. A mismatch that overwrites the previous binary violates atomic
refusal of incompatible feedback. The process exit statuses, profile bytes,
CLI explanation text and the native program's reported container state are all
real observations, not receipts.

## Scenarios

### profile-switchable collection system workflow

#### should reject a factory payload mismatch before interpreter or native execution

- Admit a compiler that checks the actual parsed factory declaration
- Reject an integer-valued factory assigned to a text-valued adaptive map
- Reject the same mismatch before publishing native output


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-PSC-001, REQ-PSC-002, REQ-PSC-007
step("Admit a compiler that checks the actual parsed factory declaration")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    return
step("Reject an integer-valued factory assigned to a text-valued adaptive map")
val (interpreted_out, interpreted_err, interpreted_code) = process_run_timeout(
    runtime, ["run", COLLECTION_WRONG_FACTORY_PROBE], 120000)
expect(interpreted_code == 0).to_be(false)
expect(interpreted_out + interpreted_err).to_contain("generic arguments do not match AdaptiveMap")
expect(interpreted_out.contains("WRONG_FACTORY_PAYLOAD_ACCEPTED")).to_be(false)
step("Reject the same mismatch before publishing native output")
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
expect(mkdir_p("build")).to_be(true)
val binary_path = "build/collection_wrong_factory_system_{getpid()}.exe"
if file_exists(binary_path):
    expect(file_delete(binary_path)).to_be(true)
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_WRONG_FACTORY_PROBE,
    "--source", "src/lib", "--output", binary_path
], 600000)
expect(build_code == 0).to_be(false)
expect(build_out + build_err).to_contain("generic arguments do not match AdaptiveMap")
expect(file_exists(binary_path)).to_be(false)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should preserve generic text and boolean keys across populated transitions

- Admit a source-matched pure-Simple compiler for generic key families
- Interpret generic text and boolean maps and sets with real replacements and removals
   - Expected: interpreted_code equals `0)  # oracle: exit status 0 is the interpreter reporting that every probe che... (full value in folded executable source)`
- Compile the identical key-family semantics fixture through LLVM
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
- Execute both generic families and check empty-string and false keys remain distinct from absence
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-PSC-002, REQ-PSC-007, REQ-PSC-008
step("Admit a source-matched pure-Simple compiler for generic key families")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
expect(mkdir_p("build")).to_be(true)
step("Interpret generic text and boolean maps and sets with real replacements and removals")
val (interpreted_out, interpreted_err, interpreted_code) = process_run_timeout(
    runtime, ["run", COLLECTION_KEY_FAMILIES_PROBE], 120000)
expect(interpreted_code).to_equal(0)  # oracle: exit status 0 is the interpreter reporting that every probe check passed
expect(interpreted_out + interpreted_err).to_contain("COLLECTION_GENERIC_KEY_FAMILIES: PASS")
step("Compile the identical key-family semantics fixture through LLVM")
val binary_path = "build/collection_key_families_system_{getpid()}.exe"
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_KEY_FAMILIES_PROBE,
    "--source", "src/lib", "--output", binary_path
], 600000)
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
step("Execute both generic families and check empty-string and false keys remain distinct from absence")
val (native_out, native_err, native_code) = process_run_timeout(binary_path, [], 120000)
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_out + native_err).to_contain("COLLECTION_GENERIC_KEY_FAMILIES: PASS")
expect(file_delete(binary_path)).to_be(true)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should compare every populated transition with an independent model on both engines

- Admit a source-matched pure-Simple compiler
- Replay 128 modeled operations from each initial algorithm in the interpreter
   - Expected: interpreted_code equals `0)  # oracle: exit status 0 is the interpreter reporting that every probe che... (full value in folded executable source)`
- Build the same independent oracle and operations through LLVM native code
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
- Check return values, contents, snapshots, and order after every operation
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-PSC-002, REQ-PSC-008
expect(mkdir_p("build")).to_be(true)
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Replay 128 modeled operations from each initial algorithm in the interpreter")
val (interpreted_out, interpreted_err, interpreted_code) = process_run_timeout(
    runtime, ["run", COLLECTION_TRANSITION_MODEL_PROBE], 120000)
expect(interpreted_code).to_equal(0)  # oracle: exit status 0 is the interpreter reporting that every probe check passed
expect(interpreted_out + interpreted_err).to_contain("COLLECTION_TRANSITION_MODEL: PASS")
step("Build the same independent oracle and operations through LLVM native code")
val binary_path = "build/collection_transition_model_system_{getpid()}.exe"
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_TRANSITION_MODEL_PROBE,
    "--source", "src/lib", "--output", binary_path
], 600000)
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
step("Check return values, contents, snapshots, and order after every operation")
val (native_out, native_err, native_code) = process_run_timeout(binary_path, [], 120000)
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_out + native_err).to_contain("COLLECTION_TRANSITION_MODEL: PASS")
expect(file_delete(binary_path)).to_be(true)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should preserve text set and map behavior across three physical algorithms

- Admit a source-matched pure-Simple compiler
- Run the attributed semantics probe through the interpreter
   - Expected: interpreted_code equals `0)  # oracle: exit status 0 is the interpreter reporting that every probe che... (full value in folded executable source)`
- Build and run the same source through LLVM native code
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-002 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Run the attributed semantics probe through the interpreter")
val (interpreted_out, interpreted_err, interpreted_code) = process_run(
    runtime, ["run", COLLECTION_SEMANTICS_PROBE])
expect(interpreted_code).to_equal(0)  # oracle: exit status 0 is the interpreter reporting that every probe check passed
expect(interpreted_out + interpreted_err).to_contain("COLLECTION_SEMANTICS: PASS")
step("Build and run the same source through LLVM native code")
val binary_path = "build/collection_semantics_system_{getpid()}.exe"
val (build_out, build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_SEMANTICS_PROBE,
    "--source", "src/lib", "--output", binary_path
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
file_delete(binary_path)
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_out + native_err).to_contain("COLLECTION_SEMANTICS: PASS")
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should preserve integer-key generic set and map behavior across three algorithms

- Admit a source-matched pure-Simple compiler
- Run the generic semantics probe through the interpreter
   - Expected: interpreted_code equals `0)  # oracle: exit status 0 is the interpreter reporting that every probe che... (full value in folded executable source)`
- Build and run the generic source through LLVM native code
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Run the generic semantics probe through the interpreter")
val (interpreted_out, interpreted_err, interpreted_code) = process_run(
    runtime, ["run", COLLECTION_GENERIC_PROBE])
expect(interpreted_code).to_equal(0)  # oracle: exit status 0 is the interpreter reporting that every probe check passed
expect(interpreted_out + interpreted_err).to_contain("COLLECTION_GENERIC_SEMANTICS: PASS")
step("Build and run the generic source through LLVM native code")
val binary_path = "build/collection_generic_semantics_system_{getpid()}.exe"
val (build_out, build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_GENERIC_PROBE,
    "--source", "src/lib", "--output", binary_path
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
file_delete(binary_path)
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_out + native_err).to_contain("COLLECTION_GENERIC_SEMANTICS: PASS")
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should apply typed factory attributes to local and field containers on both engines

- Admit a source-matched pure-Simple compiler
- Run the typed factory probe through the interpreter
   - Expected: interpreted_code equals `0)  # oracle: exit status 0 is the interpreter reporting that every probe che... (full value in folded executable source)`
- Build and run the same factory source through LLVM native code
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-002 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Run the typed factory probe through the interpreter")
val (interpreted_out, interpreted_err, interpreted_code) = process_run(
    runtime, ["run", COLLECTION_TYPED_FACTORY_PROBE])
expect(interpreted_code).to_equal(0)  # oracle: exit status 0 is the interpreter reporting that every probe check passed
expect(interpreted_out + interpreted_err).to_contain("COLLECTION_TYPED_FACTORY: PASS")
step("Build and run the same factory source through LLVM native code")
val binary_path = "build/collection_typed_factory_system_{getpid()}.exe"
val (_build_out, _build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_TYPED_FACTORY_PROBE,
    "--source", "src/lib", "--output", binary_path
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
file_delete(binary_path)
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_out + native_err).to_contain("COLLECTION_TYPED_FACTORY: PASS")
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should reject an unsupported direct ordered-map query on both engines

- Admit a source-matched pure-Simple compiler
- Run the unsupported-key probe through the interpreter
- Build and run the same probe through LLVM native code
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002 REQ-PSC-005 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Run the unsupported-key probe through the interpreter")
val (interpreted_out, interpreted_err, interpreted_code) = process_run(
    runtime, ["run", COLLECTION_UNSUPPORTED_KEY_PROBE])
expect(interpreted_code != 0).to_be(true)
expect(interpreted_out + interpreted_err).to_contain(
    "OrderedMap key type has no supported native order")
expect((interpreted_out + interpreted_err).contains(
    "UNREACHABLE_ORDERED_KEY_QUERY")).to_be(false)
step("Build and run the same probe through LLVM native code")
val binary_path = "build/collection_unsupported_key_system_{getpid()}.exe"
val (build_out, build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_UNSUPPORTED_KEY_PROBE,
    "--source", "src/lib", "--output", binary_path
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
file_delete(binary_path)
expect(native_code != 0).to_be(true)
expect(native_out + native_err).to_contain(
    "OrderedMap key type has no supported native order")
expect((native_out + native_err).contains(
    "UNREACHABLE_ORDERED_KEY_QUERY")).to_be(false)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should reject an embedded profile bound to another target on both engines

- Admit a source-matched pure-Simple compiler
- Reject the mismatched embedded target in the interpreter
- Reject the same target mismatch in LLVM native execution
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004 REQ-PSC-005 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Reject the mismatched embedded target in the interpreter")
val (interpreted_out, interpreted_err, interpreted_code) = process_run(
    runtime, ["run", COLLECTION_EMBEDDED_MISMATCH_PROBE])
expect(interpreted_code != 0).to_be(true)
expect(interpreted_out + interpreted_err).to_contain(
    "embedded collection workload does not match container site and target")
expect((interpreted_out + interpreted_err).contains(
    "UNREACHABLE_EMBEDDED_REPLAY")).to_be(false)
step("Reject the same target mismatch in LLVM native execution")
val binary_path = "build/collection_embedded_mismatch_system_{getpid()}.exe"
val (_build_out, _build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_EMBEDDED_MISMATCH_PROBE,
    "--source", "src/lib", "--output", binary_path
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
file_delete(binary_path)
expect(native_code != 0).to_be(true)
expect(native_out + native_err).to_contain(
    "embedded collection workload does not match container site and target")
expect((native_out + native_err).contains(
    "UNREACHABLE_EMBEDDED_REPLAY")).to_be(false)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should preserve a valid forced map and reject stale site feedback on both engines

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Forced storage still validates embedded feedback (expected show, folded, detail, or skip)


- Admit a source-matched pure-Simple compiler
- Run a forced attributed container with mismatched embedded feedback
- Reject the same stale feedback in a native executable
- Retain interpreter and native build evidence
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
- Retain the native refusal and verify the same outcome


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-002 REQ-PSC-004 REQ-PSC-005 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)

step("Run a forced attributed container with mismatched embedded feedback")
val (interpreted_out, interpreted_err, interpreted_code) = process_run_timeout(
    runtime, ["run", COLLECTION_FORCED_PRIOR_MISMATCH_PROBE], 120000)
expect(interpreted_code != 0).to_be(true)
expect(interpreted_code != -1).to_be(true)
expect(interpreted_out).to_contain("FORCED_PRIOR_VALID: PASS")
expect(interpreted_out + interpreted_err).to_contain(
    "embedded collection workload does not match container site and target")
expect((interpreted_out + interpreted_err).contains(
    "UNREACHABLE_FORCED_PRIOR_REPLAY")).to_be(false)

step("Reject the same stale feedback in a native executable")
val binary_path = "build/collection_forced_prior_mismatch_system_{getpid()}.exe"
_ = file_delete(binary_path)
val (build_out, build_err, build_code) = process_run_timeout(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_FORCED_PRIOR_MISMATCH_PROBE,
    "--source", "src/lib", "--output", binary_path
], 600000)
step("Retain interpreter and native build evidence")
expect(mkdir_p("build/test-artifacts/compiler")).to_be(true)
val evidence_path = "build/test-artifacts/compiler/forced-prior-mismatch-{getpid()}.txt"
val evidence_start = "interpreter_exit={interpreted_code}\n" +
    "interpreter_stdout:\n{interpreted_out}\ninterpreter_stderr:\n{interpreted_err}\n" +
    "native_build_exit={build_code}\n" +
    "native_build_stdout:\n{build_out}\nnative_build_stderr:\n{build_err}\n"
expect(file_write(evidence_path, evidence_start)).to_be(true)
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
if file_exists(binary_path):
    val (native_out, native_err, native_code) = process_run_timeout(
        binary_path, [], 120000)
    step("Retain the native refusal and verify the same outcome")
    val evidence = evidence_start + "native_exit={native_code}\n" +
        "native_stdout:\n{native_out}\nnative_stderr:\n{native_err}\n"
    expect(file_write(evidence_path, evidence)).to_be(true)
    expect(native_code != 0).to_be(true)
    expect(native_code != -1).to_be(true)
    expect(native_out).to_contain("FORCED_PRIOR_VALID: PASS")
    expect(native_out + native_err).to_contain(
        "embedded collection workload does not match container site and target")
    expect((native_out + native_err).contains(
        "UNREACHABLE_FORCED_PRIOR_REPLAY")).to_be(false)
    _ = file_delete(binary_path)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should replay paired collision evidence into all auto families on both engines

- Admit a source-matched pure-Simple compiler
- Prepare a valid exact-site profile with paired hash collision samples
   - Expected: profiles.len() equals `4)  # oracle: the collision probe declares four auto sites, and one profile i... (full value in folded executable source)`
- Run the profile through the interpreter and inspect storage and values
   - Expected: run_code equals `0)  # oracle: exit status 0 is the interpreter reporting that every probe che... (full value in folded executable source)`
- Native-build with the same profile and inspect the selected storage
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 62 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003 REQ-PSC-004 REQ-PSC-005 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
step("Prepare a valid exact-site profile with paired hash collision samples")
val source = read_file_text(COLLECTION_COLLISION_PROBE)
val parsed = collection_plan_source_sites(source, COLLECTION_COLLISION_PROBE)
expect(parsed != nil).to_be(true)
val target = "x86_64-v3"
var profiles: [AdaptiveSetWorkloadProfile] = []
var metrics: [SprofCollectionMetric] = []
for site in parsed.unwrap():
    if site.attribute == "auto":
        profiles.push(AdaptiveSetWorkloadProfile(
            site_id: site.site_id, target_profile_id: target,
            sample_count: 1, size_p95: 20, lookup_count_p95: 100,
            hit_count_p95: 80, miss_count_p95: 20))
        metrics.push(SprofCollectionMetric(
            site_id: site.site_id, target_profile_id: target,
            name: "hash_probe_count", value: 100))
        metrics.push(SprofCollectionMetric(
            site_id: site.site_id, target_profile_id: target,
            name: "hash_collision_count", value: 40))
expect(profiles.len()).to_equal(4)  # oracle: the collision probe declares four auto sites, and one profile is pushed per auto site
val identity = sprof_source_module_identity_from_text(COLLECTION_COLLISION_PROBE, source)
val profile_path = "build/collection_collision_system_{getpid()}.sprof"
val binary_path = "build/collection_collision_system_{getpid()}.exe"
expect(sprof_write_collection_profile_file_with_metrics(
    profile_path, identity, "collision-workload", [], profiles, metrics)).to_be(true)

step("Run the profile through the interpreter and inspect storage and values")
val (run_out, run_err, run_code) = process_run(runtime, [
    "run", COLLECTION_COLLISION_PROBE,
    "--collection-profile=" + profile_path,
    "--collection-module=" + identity,
    "--collection-workload=collision-workload",
    "--collection-target=" + target
])
expect(run_code).to_equal(0)  # oracle: exit status 0 is the interpreter reporting that every probe check passed
expect(run_out + run_err).to_contain("COLLISION_REPLAY: PASS")

step("Native-build with the same profile and inspect the selected storage")
val (build_out, build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_COLLISION_PROBE,
    "--source", "src/lib", "--output", binary_path,
    "--collection-profile=" + profile_path,
    "--collection-workload=collision-workload",
    "--collection-target=" + target
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_out + native_err).to_contain("COLLISION_REPLAY: PASS")
expect(file_delete(binary_path)).to_be(true)
expect(file_delete(profile_path)).to_be(true)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

#### should capture exact sites and replay their load in a native build

- Admit a source-matched pure-Simple compiler
- Capture a workload from independently attributed set and map sites
   - Expected: capture_code equals `0)  # oracle: exit status 0 is the capture probe finishing with its profile w... (full value in folded executable source)`
- Explain the admitted exact-site plan and its evidence
   - Expected: explain_code equals `0)  # oracle: exit status 0 is the explain command accepting the exact-site p... (full value in folded executable source)`
- Build and execute the probe with its captured profile
   - Expected: build_code equals `0)  # oracle: exit status 0 is native-build publishing the executable`
   - Expected: native_code equals `0)  # oracle: exit status 0 is the native executable reporting that every pro... (full value in folded executable source)`
   - Expected: collection_system_field(native_output, "COLLECTION_HOT_PREINSERT_HASH:") equals `true`
   - Expected: collection_system_field(native_output, "COLLECTION_MAP_PREINSERT_HASH:") equals `true`
   - Expected: collection_system_field(native_output, "COLLECTION_COLD_PREINSERT_HASH:") equals `false`
   - Expected: collection_system_field(native_output, "COLLECTION_FORCED_PREINSERT_HASH:") equals `false`
- Reject a mismatched target without replacing the admitted binary
   - Expected: rejected_code equals `1)  # oracle: exit status 1 is native-build refusing a profile with no sample... (full value in folded executable source)`
   - Expected: preserved_code equals `0)  # oracle: exit status 0 is the previously admitted binary still running a... (full value in folded executable source)`
   - Expected: preserved_out equals `native_out`
   - Expected: preserved_err equals `native_err`


<details>
<summary>Executable SSpec</summary>

Runnable source: 91 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003 REQ-PSC-004 REQ-PSC-005 REQ-PSC-006 REQ-PSC-008
step("Admit a source-matched pure-Simple compiler")
val runtime = admit_pure_simple_runtime()
if runtime == "":
    fail("MissingEvidence: source-matched pure-Simple runtime is unavailable")
    return
val previous_no_stub = env_get("SIMPLE_NO_STUB_FALLBACK") ?? ""
expect(env_set("SIMPLE_NO_STUB_FALLBACK", "1")).to_be(true)
val profile_path = "build/collection_system_{getpid()}.sprof"
val binary_path = "build/collection_system_{getpid()}.exe"
val identity = sprof_source_module_identity(COLLECTION_SYSTEM_PROBE)

step("Capture a workload from independently attributed set and map sites")
val (capture_out, capture_err, capture_code) = process_run(runtime, [
    "run", COLLECTION_SYSTEM_PROBE,
    "--collection-profile-out=" + profile_path,
    "--collection-module=" + identity,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3"
])
val capture = capture_out + capture_err
val hot_site = collection_system_field(capture, "COLLECTION_HOT_SITE:")
val map_site = collection_system_field(capture, "COLLECTION_MAP_SITE:")
val profile_body = if file_exists(profile_path): read_file_text(profile_path) else: ""
expect(capture_code).to_equal(0)  # oracle: exit status 0 is the capture probe finishing with its profile written
expect(capture).to_contain("COLLECTION_PROFILE_CLI: PASS")
expect(hot_site).to_start_with("ast://")
expect(map_site).to_start_with("ast://")
expect(profile_body).to_contain("name=hash_probe_count")
expect(profile_body).to_contain("name=hash_collision_count")

step("Explain the admitted exact-site plan and its evidence")
val (explain_out, explain_err, explain_code) = process_run(runtime, [
    "optimize", COLLECTION_SYSTEM_PROBE, "--explain-collection-plan",
    "--profile=" + profile_path,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3", "--site=" + hot_site
])
expect(explain_code).to_equal(0)  # oracle: exit status 0 is the explain command accepting the exact-site profile
expect(explain_out + explain_err).to_contain("profile.status=admitted-exact-site")
expect(explain_out + explain_err).to_contain("selected=hash")
# PSC-AC-006: expose every alternative and the safety/memory boundary.
expect(explain_out + explain_err).to_contain("rejected.linear=")
expect(explain_out + explain_err).to_contain("rejected.hash=")
expect(explain_out + explain_err).to_contain("rejected.ordered=")
expect(explain_out + explain_err).to_contain("guard.initializer=")
expect(explain_out + explain_err).to_contain("guard.key_order=")
expect(explain_out + explain_err).to_contain("extra_memory_bytes=")
expect(explain_out + explain_err).to_contain("fallback=")

step("Build and execute the probe with its captured profile")
val (build_out, build_err, build_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--mode=one-binary",
    "--entry-closure", "--entry", COLLECTION_SYSTEM_PROBE,
    "--source", "src/lib", "--output", binary_path,
    "--collection-profile=" + profile_path,
    "--collection-workload=lookup-workload",
    "--collection-target=x86_64-v3"
])
expect(build_code).to_equal(0)  # oracle: exit status 0 is native-build publishing the executable
expect(file_exists(binary_path)).to_be(true)
val (native_out, native_err, native_code) = process_run(binary_path, [])
val native_output = native_out + native_err
expect(native_code).to_equal(0)  # oracle: exit status 0 is the native executable reporting that every probe check passed
expect(native_output).to_contain("COLLECTION_PROFILE_CLI: PASS")
expect(collection_system_field(native_output, "COLLECTION_HOT_PREINSERT_HASH:")).to_equal("true")
expect(collection_system_field(native_output, "COLLECTION_MAP_PREINSERT_HASH:")).to_equal("true")
expect(collection_system_field(native_output, "COLLECTION_COLD_PREINSERT_HASH:")).to_equal("false")
expect(collection_system_field(native_output, "COLLECTION_FORCED_PREINSERT_HASH:")).to_equal("false")

step("Reject a mismatched target without replacing the admitted binary")
val (_rejected_out, rejected_err, rejected_code) = process_run(runtime, [
    "native-build", "--backend=llvm", "--entry-closure",
    "--entry", COLLECTION_SYSTEM_PROBE, "--source", "src/lib",
    "--output", binary_path,
    "--collection-profile=" + profile_path,
    "--collection-workload=lookup-workload",
    "--collection-target=aarch64-neon"
])
val binary_preserved = file_exists(binary_path)
# PSC-AC-004: an empty or overwritten file must not satisfy preservation.
val (preserved_out, preserved_err, preserved_code) = process_run_timeout(binary_path, [], 120000)
file_delete(binary_path)
file_delete(profile_path)
expect(rejected_code).to_equal(1)  # oracle: exit status 1 is native-build refusing a profile with no samples for the requested target
expect(rejected_err).to_contain("no samples for target")
expect(binary_preserved).to_be(true)
expect(preserved_code).to_equal(0)  # oracle: exit status 0 is the previously admitted binary still running after the refused build
expect(preserved_out).to_equal(native_out)
expect(preserved_err).to_equal(native_err)
expect(env_set("SIMPLE_NO_STUB_FALLBACK", previous_no_stub)).to_be(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-008):`
- `REQ-PSC-002`
- `REQ-PSC-007`
- `REQ-PSC-008`
- `REQ-PSC-005`
- `REQ-PSC-004`
- `REQ-PSC-003`
- `REQ-PSC-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `833e3605d03ef4ef7e2feb8af6786dc7b051ccf7da7ef6a152a8104ab4a15ffd`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `833e3605d03ef4ef7e2feb8af6786dc7b051ccf7da7ef6a152a8104ab4a15ffd`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `833e3605d03ef4ef7e2feb8af6786dc7b051ccf7da7ef6a152a8104ab4a15ffd`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.spl
mirror: doc/06_spec/03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.spl:102:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should reject a factory payload mismatch before interpreter or native execution' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.spl:132:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should preserve generic text and boolean keys across populated transitions' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.spl:163:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should compare every populated transition with an independent model on both engines' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/03_system/app/compiler/feature/profile_switchable_container_algorithms_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
