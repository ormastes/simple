# driver_collection_sites_spec

> Two driver module tables, `native_parsed_classifications` (module name ->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# driver_collection_sites_spec

Two driver module tables, `native_parsed_classifications` (module name ->

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/driver_collection_sites_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Two driver module tables, `native_parsed_classifications` (module name ->
"this module has no code of its own") and `native_parsed_objectless_proofs`
(module name -> proof text), are config-selected collection sites. This spec
shows that the driver records and reads a module the same way whether each
table is its builtin Dict (the default) or a selected alternative map, and that
with nothing selected the Dict really is the store. Readers are driver authors
who convert another table and want to see the seam pattern in use.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/driver/driver_collection_sites_spec.spl
Select the tables with SIMPLE_COLLECTION_POLICY_SDN=<rules file>; unset keeps
both on the builtin Dict.
## Compatibility and limitations
Interpreter lane. The two driver methods are called directly on a fresh
driver; no source is compiled. The third use site, the frozen-objectless check
inside the native object loop of `driver_aot_native_output.spl`, reads through
`driver_native_parsed_objectless_proof_stored_v1`, which is called directly;
the loop itself needs a full native build and is not reached here.
## Verification guidance and troubleshooting
A record that differs between "off" and a selected algorithm means a use site
reads one store and writes the other: check that every site of the table tests
the same `*_alt` handle.

## Scenarios

### driver module tables as selected collection sites

#### records a module as objectless or bodyful and answers nothing for an unrecorded one

- With nothing selected the builtin Dict is the store
   - Expected: off[0] equals ``
   - Expected: off[1] equals `objectless`
   - Expected: off[2] equals `bodyful`
   - Expected: off[3] equals ``
   - Expected: off[4] equals ``
   - Expected: off[5] equals `"dict:2:-1")  # oracle: two modules recorded in the Dict; -1 is the "not sele... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLDRV-01
step("With nothing selected the builtin Dict is the store")
val off = record_kinds("off")
expect(off[0]).to_equal("")
expect(off[1]).to_equal("objectless")
expect(off[2]).to_equal("bodyful")
expect(off[3]).to_equal("")
expect(off[4]).to_equal("")
expect(off[5]).to_equal("dict:2:-1")  # oracle: two modules recorded in the Dict; -1 is the "not selected" handle
```

</details>

#### answers the same records from a linear, hash or ordered table

- Both tables selected as {algorithm}
   - Expected: on[0] equals `off[0]`
   - Expected: on[1] equals `off[1]`
   - Expected: on[2] equals `off[2]`
   - Expected: on[3] equals `off[3]`
   - Expected: on[4] equals `off[4]`
   - Expected: on[5] equals `"alt:2:0")  # oracle: two modules in the alternative map, none in the unused ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLDRV-02
val off = record_kinds("off")
for algorithm in ["linear", "hash", "ordered"]:
    step("Both tables selected as {algorithm}")
    val on = record_kinds(algorithm)
    expect(on[0]).to_equal(off[0])
    expect(on[1]).to_equal(off[1])
    expect(on[2]).to_equal(off[2])
    expect(on[3]).to_equal(off[3])
    expect(on[4]).to_equal(off[4])
    expect(on[5]).to_equal("alt:2:0")  # oracle: two modules in the alternative map, none in the unused Dict
```

</details>

#### keeps an objectless proof only for a module recorded as objectless

- Proof table with {algorithm}
   - Expected: installed.is_ok() is true
   - Expected: has_bodyful is false
   - Expected: proofs <= 1 is true
- Recording the facade again as bodyful drops its proof
   - Expected: left equals `0)  # oracle: no module is objectless any more`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLDRV-02
for algorithm in ["off", "hash"]:
    step("Proof table with {algorithm}")
    collection_site_select_clear_v1()
    if algorithm != "off":
        val installed = collection_site_select_install_v1([COLLECTION_SITE_DRIVER_PARSED_OBJECTLESS_PROOFS], [algorithm])
        expect(installed.is_ok()).to_equal(true)
    var driver = CompilerDriver.create(driver_core_compile_options_default())
    driver.capture_native_parsed_objectless_v1(true, facade())
    driver.capture_native_parsed_objectless_v1(false, bodyful())
    val alt = driver.ctx.native_parsed_objectless_proofs_alt
    val proofs = if alt < 0: driver.ctx.native_parsed_objectless_proofs.len() else: site_alt_text_text_len_v1(alt)
    val has_bodyful = if alt < 0: driver.ctx.native_parsed_objectless_proofs.has("sites.impl") else: site_alt_text_text_has_v1(alt, "sites.impl")
    expect(has_bodyful).to_equal(false)
    expect(proofs <= 1).to_equal(true)
    step("Recording the facade again as bodyful drops its proof")
    driver.capture_native_parsed_objectless_v1(false, facade())
    val left = if alt < 0: driver.ctx.native_parsed_objectless_proofs.len() else: site_alt_text_text_len_v1(alt)
    expect(left).to_equal(0)  # oracle: no module is objectless any more
    collection_site_select_clear_v1()
```

</details>

#### writes no proof for an objectless module whose source has no path

- A proof needs a module name, a path and a source digest; without a path none is stored ({algorithm})
   - Expected: installed.is_ok() is true
   - Expected: proofs equals `0)  # oracle: the only recorded module produced no proof`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLDRV-02
for algorithm in ["off", "ordered"]:
    step("A proof needs a module name, a path and a source digest; without a path none is stored ({algorithm})")
    collection_site_select_clear_v1()
    if algorithm != "off":
        val installed = collection_site_select_install_v1([COLLECTION_SITE_DRIVER_PARSED_OBJECTLESS_PROOFS], [algorithm])
        expect(installed.is_ok()).to_equal(true)
    var driver = CompilerDriver.create(driver_core_compile_options_default())
    driver.capture_native_parsed_objectless_v1(true, SourceFile(path: "", content: "", module_name: "sites.pathless"))
    val alt = driver.ctx.native_parsed_objectless_proofs_alt
    val proofs = if alt < 0: driver.ctx.native_parsed_objectless_proofs.len() else: site_alt_text_text_len_v1(alt)
    expect(proofs).to_equal(0)  # oracle: the only recorded module produced no proof
    collection_site_select_clear_v1()
```

</details>

<details>
<summary>Advanced: answers the stored proof that the native object loop reads, from either store</summary>

#### answers the stored proof that the native object loop reads, from either store

- The native object loop reads a module's proof through one lookup ({algorithm})
   - Expected: installed.is_ok() is true
   - Expected: stored.is_some() is true
   - Expected: stored.unwrap().len() equals `64)  # oracle: a proof is a sha256 hex digest`
   - Expected: driver_native_parsed_objectless_proof_stored_v1(driver.ctx, "sites.impl").is_some() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLDRV-02
for algorithm in ["off", "hash"]:
    step("The native object loop reads a module's proof through one lookup ({algorithm})")
    collection_site_select_clear_v1()
    if algorithm != "off":
        val installed = collection_site_select_install_v1([COLLECTION_SITE_DRIVER_PARSED_OBJECTLESS_PROOFS], [algorithm])
        expect(installed.is_ok()).to_equal(true)
    var driver = CompilerDriver.create(driver_core_compile_options_default())
    driver.capture_native_parsed_objectless_v1(true, facade())
    driver.capture_native_parsed_objectless_v1(false, bodyful())
    val stored = driver_native_parsed_objectless_proof_stored_v1(driver.ctx, "sites.facade")
    expect(stored.is_some()).to_equal(true)
    expect(stored.unwrap().len()).to_equal(64)  # oracle: a proof is a sha256 hex digest
    expect(driver_native_parsed_objectless_proof_stored_v1(driver.ctx, "sites.impl").is_some()).to_equal(false)  # oracle: a bodyful module has no proof
    collection_site_select_clear_v1()
```

</details>


</details>

#### selects the driver tables from the policy file named by the environment

- CompilerDriver.create latches the shipped policy when SIMPLE_COLLECTION_POLICY_SDN names it
   - Expected: classes >= 0 is true
   - Expected: proofs >= 0 is true
   - Expected: site_alt_text_bool_algorithm_v1(classes) equals `linear`
   - Expected: site_alt_text_text_algorithm_v1(proofs) equals `hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLDRV-01
step("CompilerDriver.create latches the shipped policy when SIMPLE_COLLECTION_POLICY_SDN names it")
collection_site_select_clear_v1()
env_set("SIMPLE_COLLECTION_POLICY_SDN", "config/data_policy/compiler_collections_v1.sdn")
var driver = CompilerDriver.create(driver_core_compile_options_default())
val _removed = env_remove_process("SIMPLE_COLLECTION_POLICY_SDN")
val classes = driver.ctx.native_parsed_classifications_alt
val proofs = driver.ctx.native_parsed_objectless_proofs_alt
expect(classes >= 0).to_equal(true)
expect(proofs >= 0).to_equal(true)
expect(site_alt_text_bool_algorithm_v1(classes)).to_equal("linear")  # oracle: the shipped file pins classifications to linear
expect(site_alt_text_text_algorithm_v1(proofs)).to_equal("hash")  # oracle: and objectless proofs to hash
collection_site_select_clear_v1()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-COLLDRV-01`
- `REQ-COLLDRV-02`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `60c7cea78ea174f7dc4669cd1e9baab336ed79146c5e33787836058a9c009919`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `60c7cea78ea174f7dc4669cd1e9baab336ed79146c5e33787836058a9c009919`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `60c7cea78ea174f7dc4669cd1e9baab336ed79146c5e33787836058a9c009919`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **90/100**; effective score: **90/100**; blockers: **0**.

SSpec documentization score: 90/100
source: 01_unit/compiler/driver/driver_collection_sites_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/driver_collection_sites_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=55 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/driver_collection_sites_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/driver_collection_sites_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'records a module as objectless or bodyful and answers nothing for an unrecorded one' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_collection_sites_spec.spl:90:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers the same records from a linear, hash or ordered table' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_collection_sites_spec.spl:157:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'selects the driver tables from the policy file named by the environment' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/driver_collection_sites_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/driver/driver_collection_sites_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
