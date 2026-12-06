# Previous-Version Consumer Corpus: C-Callback ABI & Disposal Contract

> Verifies Gate 2 and Gate 5 FFI/ABI compatibility and previous-version consumer corpus guarantees: 1. `release/version.sdn` (`compiler_abi: 7`) matches the pinned ABI constant in `test/fixtures/release_1_0/c_callback_consumer/callback_lib.h` (`SIMPLE_CONSUMER_ABI_V1 7u`). 2. Compiling and executing the C-callback consumer fixture (`callback_lib.c` + `callback_consumer_harness.c`) with `gcc -std=c11 -Wall -Wextra -Werror` verifies C struct layout/alignment (`sizeof(SimpleConsumerRecordV1) == 24`), fail-closed ABI mismatch rejection (`6` and `99` before allocation/activation), multi-record callback ownership forwarding, and exact-once `drop_fn` disposal with post-dispose invoke and double-dispose rejection. 3. Both fixtures of the 1.0 previous-version consumer corpus (`two_pkg_cli` and `c_callback_consumer`) exist on disk and are referenced in `doc/07_guide/release/simple_1_x_compatibility_policy.md`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Previous-Version Consumer Corpus: C-Callback ABI & Disposal Contract

Verifies Gate 2 and Gate 5 FFI/ABI compatibility and previous-version consumer corpus guarantees: 1. `release/version.sdn` (`compiler_abi: 7`) matches the pinned ABI constant in `test/fixtures/release_1_0/c_callback_consumer/callback_lib.h` (`SIMPLE_CONSUMER_ABI_V1 7u`). 2. Compiling and executing the C-callback consumer fixture (`callback_lib.c` + `callback_consumer_harness.c`) with `gcc -std=c11 -Wall -Wextra -Werror` verifies C struct layout/alignment (`sizeof(SimpleConsumerRecordV1) == 24`), fail-closed ABI mismatch rejection (`6` and `99` before allocation/activation), multi-record callback ownership forwarding, and exact-once `drop_fn` disposal with post-dispose invoke and double-dispose rejection. 3. Both fixtures of the 1.0 previous-version consumer corpus (`two_pkg_cli` and `c_callback_consumer`) exist on disk and are referenced in `doc/07_guide/release/simple_1_x_compatibility_policy.md`.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-010 |
| Category | Release Engineering, FFI & Compatibility |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/consumer_corpus_c_callback_abi_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 2 and Gate 5 FFI/ABI compatibility and previous-version consumer
corpus guarantees:
1. `release/version.sdn` (`compiler_abi: 7`) matches the pinned ABI constant in
   `test/fixtures/release_1_0/c_callback_consumer/callback_lib.h` (`SIMPLE_CONSUMER_ABI_V1 7u`).
2. Compiling and executing the C-callback consumer fixture (`callback_lib.c` +
   `callback_consumer_harness.c`) with `gcc -std=c11 -Wall -Wextra -Werror`
   verifies C struct layout/alignment (`sizeof(SimpleConsumerRecordV1) == 24`),
   fail-closed ABI mismatch rejection (`6` and `99` before allocation/activation),
   multi-record callback ownership forwarding, and exact-once `drop_fn` disposal
   with post-dispose invoke and double-dispose rejection.
3. Both fixtures of the 1.0 previous-version consumer corpus (`two_pkg_cli` and
   `c_callback_consumer`) exist on disk and are referenced in
   `doc/07_guide/release/simple_1_x_compatibility_policy.md`.

## Syntax
```simple
use std.nogc_sync_mut.env.platform.{get_temp_dir}
use std.nogc_sync_mut.io.dir_ops.{dir_remove_all}
use std.nogc_sync_mut.io.file_ops.{secure_temp_dir, file_exists, file_read}
use std.nogc_sync_mut.io.process_ops.{process_run}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/release/feature/consumer_corpus_c_callback_abi_spec.spl
```

## Compatibility and limitations
Compiles and runs the C11 fixture inside an isolated `secure_temp_dir` that is
removed before test completion, without mutating repository fixtures.

## Scenarios

### Previous-version consumer corpus and C-callback ABI contract

#### version authority and C-callback header pin

#### pins SIMPLE_CONSUMER_ABI_V1 to match release/version.sdn compiler_abi

- Read release/version.sdn and callback_lib.h
- Assert compiler_abi: 7 matches SIMPLE_CONSUMER_ABI_V1 7u


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read release/version.sdn and callback_lib.h")
val version_sdn = file_read(VERSION_SDN_PATH)
val header = file_read(CALLBACK_HEADER_PATH)

step("Assert compiler_abi: 7 matches SIMPLE_CONSUMER_ABI_V1 7u")
expect(version_sdn).to_contain("compiler_abi: 7")
expect(header).to_contain("#define SIMPLE_CONSUMER_ABI_V1 7u")
```

</details>

#### C-callback SFFI layout, ABI rejection, and exact-once disposal

#### compiles with strict C11 warnings and passes all ABI, callback, and disposal checks

- Create an isolated temporary build directory
- Compile callback_lib.c and callback_consumer_harness.c with gcc -std=c11 -Wall -Wextra -Werror
- Execute compiled C-callback harness and collect canonical SDN output
   - Expected: cleaned is true
- Assert exit code 0 and every SDN verification field
   - Expected: run_rc equals `0`
   - Expected: run_err equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an isolated temporary build directory")
val scope = match secure_temp_dir(get_temp_dir(), "simple-c-cb-"):
    Ok(path): path
    Err(reason):
        fail("secure_temp_dir failed: " + reason)
        ""
val bin_path = scope + "/callback_consumer_harness"

step("Compile callback_lib.c and callback_consumer_harness.c with gcc -std=c11 -Wall -Wextra -Werror")
val (cc_out, cc_err, cc_rc) = process_run("gcc", [
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-I",
    "test/fixtures/release_1_0/c_callback_consumer",
    CALLBACK_LIB_PATH,
    CALLBACK_HARNESS_PATH,
    "-o",
    bin_path
])
if cc_rc != 0:
    val _cleaned = dir_remove_all(scope)
    fail("gcc failed: " + cc_out + "\n" + cc_err)

step("Execute compiled C-callback harness and collect canonical SDN output")
val (run_out, run_err, run_rc) = process_run(bin_path, [])
val cleaned = dir_remove_all(scope)
expect(cleaned).to_equal(true)

step("Assert exit code 0 and every SDN verification field")
expect(run_rc).to_equal(0)
expect(run_err).to_equal("")
expect(run_out).to_contain("schema: simple-c-callback-consumer-check/1")
expect(run_out).to_contain("abi_version: 7")
expect(run_out).to_contain("record_size: 24")
expect(run_out).to_contain("callback_invocations: 3")
expect(run_out).to_contain("disposals: 1")
expect(run_out).to_contain("double_dispose_rejected: true")
expect(run_out).to_contain("post_dispose_invoke_rejected: true")
expect(run_out).to_contain("abi_mismatch_rejected: true")
expect(run_out).to_contain("status: \"passed\"")
```

</details>

#### 1.0 consumer corpus and compatibility policy linkage

#### retains both two-package CLI and C-callback fixtures referenced from the compatibility policy

- Verify both consumer corpus fixtures exist on disk
   - Expected: file_exists(TWO_PKG_MAIN_PATH) is true
   - Expected: file_exists(TWO_PKG_LIB_PATH) is true
   - Expected: file_exists(CALLBACK_LIB_PATH) is true
- Verify simple_1_x_compatibility_policy.md references both consumer corpus fixtures


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify both consumer corpus fixtures exist on disk")
expect(file_exists(TWO_PKG_MAIN_PATH)).to_equal(true)
expect(file_exists(TWO_PKG_LIB_PATH)).to_equal(true)
expect(file_exists(CALLBACK_LIB_PATH)).to_equal(true)

step("Verify simple_1_x_compatibility_policy.md references both consumer corpus fixtures")
val policy_doc = file_read(COMPAT_POLICY_PATH)
expect(policy_doc).to_contain("test/fixtures/release_1_0/two_pkg_cli/")
expect(policy_doc).to_contain("test/fixtures/release_1_0/c_callback_consumer/")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
