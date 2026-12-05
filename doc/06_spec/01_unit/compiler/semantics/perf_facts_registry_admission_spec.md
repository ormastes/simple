# perf_facts_registry_admission_spec

> Executable specification of the collection-operation registry admission

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 21 | 21 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_facts_registry_admission_spec

Executable specification of the collection-operation registry admission

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_facts_registry_admission_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the collection-operation registry admission
boundary for the owners of `src/compiler/35.semantics/perf_facts/registry.spl`
and `registry_schema.spl`. The registry turns reviewed SDN text into typed
operation facts that the performance analyzer may trust; everything that is not
provably well-formed must be refused with a stable error code.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_facts_registry_admission_spec.spl`.
Each scenario starts from one valid fixture row (`fixture.array.map`), breaks
exactly one contract, and observes the exact refusal code, so a failure names
the guard that stopped working.

## Compatibility and limitations
The fixture is unit-test evidence only, never production metadata. The bind loop
needs no post-`register` validity check: the row parser already rejects every
shape `register` would refuse, and the last scenario pins that.

## Verification guidance and troubleshooting
A size-guard failure means the 64 KiB, 256-row, or 4096-binding bound moved. A
field-set failure means the closed schema accepted an unknown or missing field.
A cross-field failure means the parser accepted contradictory cost, key,
allocation, or materialization claims.

## Scenarios

### collection registry admission: size bounds and document shape

#### refuses an empty document and a document over the 64 KiB bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse an empty string
   - Expected: ra_error("") equals `"collection-registry-source-size-invalid")  # oracle: a zero-length document ... (full value in folded executable source)`
- Parse a document one byte over 65536 bytes of padding
   - Expected: ra_error(padding) equals `"collection-registry-source-size-invalid")  # oracle: 65537 bytes is one past... (full value in folded executable source)`
- Parse a document of exactly 65536 bytes


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-012
step("Parse an empty string")
expect(ra_error("")).to_equal("collection-registry-source-size-invalid")  # oracle: a zero-length document carries no schema header, so the size guard must name it
step("Parse a document one byte over 65536 bytes of padding")
val padding = "#".repeat(65537)
expect(ra_error(padding)).to_equal("collection-registry-source-size-invalid")  # oracle: 65537 bytes is one past the 65536 limit declared in registry.spl
step("Parse a document of exactly 65536 bytes")
val at_limit = "#".repeat(65536)
expect(ra_error(at_limit)).to_not_equal("collection-registry-source-size-invalid")  # oracle: 65536 bytes is the largest admitted size, so the size guard must not fire
```

</details>

#### refuses malformed SDN, SDN with parser issues, and a non-object root

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse text whose brackets never close
   - Expected: ra_error("operations: [") equals `"collection-registry-sdn-invalid")  # oracle: an unterminated array cannot be... (full value in folded executable source)`
- Parse a document that repeats a key
   - Expected: ra_error(ra_source() + "metadata_version: forged\n") equals `"collection-registry-sdn-issues")  # oracle: duplicate keys are reported as p... (full value in folded executable source)`
- Parse a bare scalar document
   - Expected: ra_error("42") equals `"collection-registry-object-required")  # oracle: the root must be an object,... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Parse text whose brackets never close")
expect(ra_error("operations: [")).to_equal("collection-registry-sdn-invalid")  # oracle: an unterminated array cannot be parsed at all
step("Parse a document that repeats a key")
expect(ra_error(ra_source() + "metadata_version: forged\n")).to_equal("collection-registry-sdn-issues")  # oracle: duplicate keys are reported as parser issues instead of last-wins
step("Parse a bare scalar document")
expect(ra_error("42")).to_equal("collection-registry-object-required")  # oracle: the root must be an object, a number is not
```

</details>

#### refuses a root with a missing field even when the field count still matches

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Rename the operations field so the count stays at three
   - Expected: ra_error(swapped) equals `"collection-registry-field-set-invalid")  # oracle: three keys are present bu... (full value in folded executable source)`
- Add a fourth field
   - Expected: ra_error(ra_source() + "extra: true\n") equals `"collection-registry-field-set-invalid")  # oracle: four keys differ in count... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Rename the operations field so the count stays at three")
val swapped = ra_source().replace("operations:", "rows:")
expect(ra_error(swapped)).to_equal("collection-registry-field-set-invalid")  # oracle: three keys are present but one is not in the closed set
step("Add a fourth field")
expect(ra_error(ra_source() + "extra: true\n")).to_equal("collection-registry-field-set-invalid")  # oracle: four keys differ in count from the closed three-key set
```

</details>

#### refuses an unsupported schema version and an operations value that is not a list

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse documents whose schema string is v9, whose operations value is a scalar, and whose schema field is a number or blank
   - Expected: ra_error(ra_source().replace("operations/v1", "operations/v9")) equals `"collection-registry-schema-unsupported")  # oracle: only the v1 schema strin... (full value in folded executable source)`
   - Expected: ra_error(scalar) equals `"collection-registry-operations-invalid")  # oracle: a scalar cannot carry rows`
   - Expected: ra_error(numeric) equals `"collection-registry-text-required:schema_version")  # oracle: the schema fie... (full value in folded executable source)`
   - Expected: ra_error(blank) equals `"collection-registry-empty-text:schema_version")  # oracle: whitespace-only t... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Parse documents whose schema string is v9, whose operations value is a scalar, and whose schema field is a number or blank")
expect(ra_error(ra_source().replace("operations/v1", "operations/v9"))).to_equal("collection-registry-schema-unsupported")  # oracle: only the v1 schema string is admitted
val scalar = "schema_version: \"simple.collection-operations/v1\"\nmetadata_version: \"fixture-v1\"\noperations: 7\n"
expect(ra_error(scalar)).to_equal("collection-registry-operations-invalid")  # oracle: a scalar cannot carry rows
val numeric = "schema_version: 5\nmetadata_version: \"fixture-v1\"\noperations: []\n"
expect(ra_error(numeric)).to_equal("collection-registry-text-required:schema_version")  # oracle: the schema field must be text
val blank = "schema_version: \"  \"\nmetadata_version: \"fixture-v1\"\noperations: []\n"
expect(ra_error(blank)).to_equal("collection-registry-empty-text:schema_version")  # oracle: whitespace-only text is treated as empty
```

</details>

#### refuses more than 256 operation rows before inspecting any row

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Declare 257 placeholder rows
   - Expected: ra_error(over) equals `"collection-registry-operation-count-invalid")  # oracle: 256 commas plus one... (full value in folded executable source)`
- Declare exactly 256 placeholder rows
   - Expected: ra_error(at_limit) equals `"collection-registry-object-required")  # oracle: 256 rows pass the count gua... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Declare 257 placeholder rows")
val header = "schema_version: \"simple.collection-operations/v1\"\nmetadata_version: \"fixture-v1\"\noperations: ["
val over = header + "1, ".repeat(256) + "1]\n"
expect(ra_error(over)).to_equal("collection-registry-operation-count-invalid")  # oracle: 256 commas plus one tail is 257 rows, one past the limit
step("Declare exactly 256 placeholder rows")
val at_limit = header + "1, ".repeat(255) + "1]\n"
expect(ra_error(at_limit)).to_equal("collection-registry-object-required")  # oracle: 256 rows pass the count guard and then fail on the first non-object row
```

</details>

### collection registry admission: closed row contract

#### refuses a row that is not an object, lacks a field, or has an extra field

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse rows that are a number, miss one field, or carry an unknown field
   - Expected: ra_error(header) equals `"collection-registry-object-required")  # oracle: a number is not a row object`
   - Expected: ra_error(source.replace("    materializes: true\n", "")) equals `"collection-registry-field-set-invalid")  # oracle: dropping one of 24 fields... (full value in folded executable source)`
   - Expected: ra_error(source.replace("    materializes: true\n", "    mystery: true\n")) equals `"collection-registry-field-set-invalid")  # oracle: 24 fields remain but one ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Parse rows that are a number, miss one field, or carry an unknown field")
val header = "schema_version: \"simple.collection-operations/v1\"\nmetadata_version: \"fixture-v1\"\noperations: [5]\n"
expect(ra_error(header)).to_equal("collection-registry-object-required")  # oracle: a number is not a row object
val source = ra_source()
expect(ra_error(source.replace("    materializes: true\n", ""))).to_equal("collection-registry-field-set-invalid")  # oracle: dropping one of 24 fields changes the count
expect(ra_error(source.replace("    materializes: true\n", "    mystery: true\n"))).to_equal("collection-registry-field-set-invalid")  # oracle: 24 fields remain but one is outside the closed set
```

</details>

#### refuses ill-typed backend lists

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Replace the backends list with a scalar, an empty list, a number, an unknown name, a duplicate, and each admitted name
   - Expected: ra_error(source.replace(listed, "backends: 3")) equals `"collection-registry-backends-invalid")  # oracle: backends must be a list`
   - Expected: ra_error(source.replace(listed, "backends: []")) equals `"collection-registry-backends-empty")  # oracle: an operation with no backend... (full value in folded executable source)`
   - Expected: ra_error(source.replace(listed, "backends: [4]")) equals `"collection-registry-backend-unsupported")  # oracle: a number is not a backe... (full value in folded executable source)`
   - Expected: ra_error(source.replace(listed, "backends: [\"gpu\"]")) equals `"collection-registry-backend-unsupported")  # oracle: gpu is not one of the f... (full value in folded executable source)`
   - Expected: ra_error(source.replace(listed, "backends: [\"jit\", \"jit\"]")) equals `"collection-registry-backend-duplicate")  # oracle: a backend is listed once`
   - Expected: ra_error(source.replace(listed, "backends: [\"" + backend + "\"]")) equals `"accepted")  # oracle: each of the five admitted backends is accepted alone`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Replace the backends list with a scalar, an empty list, a number, an unknown name, a duplicate, and each admitted name")
val source = ra_source()
val listed = "backends: [\"interpreter\", \"native\"]"
expect(ra_error(source.replace(listed, "backends: 3"))).to_equal("collection-registry-backends-invalid")  # oracle: backends must be a list
expect(ra_error(source.replace(listed, "backends: []"))).to_equal("collection-registry-backends-empty")  # oracle: an operation with no backend can never run
expect(ra_error(source.replace(listed, "backends: [4]"))).to_equal("collection-registry-backend-unsupported")  # oracle: a number is not a backend name
expect(ra_error(source.replace(listed, "backends: [\"gpu\"]"))).to_equal("collection-registry-backend-unsupported")  # oracle: gpu is not one of the five admitted backends
expect(ra_error(source.replace(listed, "backends: [\"jit\", \"jit\"]"))).to_equal("collection-registry-backend-duplicate")  # oracle: a backend is listed once
for backend in ["interpreter", "jit", "llvm", "native", "bootstrap"]:
    expect(ra_error(source.replace(listed, "backends: [\"" + backend + "\"]"))).to_equal("accepted")  # oracle: each of the five admitted backends is accepted alone
```

</details>

#### refuses wrongly typed scalar fields

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Replace one integer, boolean and text field with a value of the wrong type
   - Expected: ra_error(source.replace("cardinality_value: -1", "cardinality_value: \"x\"")) equals `"collection-registry-integer-required:cardinality_value")  # oracle: integer ... (full value in folded executable source)`
   - Expected: ra_error(source.replace("reads: true", "reads: 1")) equals `"collection-registry-boolean-required:reads")  # oracle: boolean fields rejec... (full value in folded executable source)`
   - Expected: ra_error(source.replace("stable_name: \"fixture.array.map\"", "stable_name: 9")) equals `"collection-registry-text-required:stable_name")  # oracle: text fields rejec... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Replace one integer, boolean and text field with a value of the wrong type")
val source = ra_source()
expect(ra_error(source.replace("cardinality_value: -1", "cardinality_value: \"x\""))).to_equal("collection-registry-integer-required:cardinality_value")  # oracle: integer fields reject text
expect(ra_error(source.replace("reads: true", "reads: 1"))).to_equal("collection-registry-boolean-required:reads")  # oracle: boolean fields reject numbers
expect(ra_error(source.replace("stable_name: \"fixture.array.map\"", "stable_name: 9"))).to_equal("collection-registry-text-required:stable_name")  # oracle: text fields reject numbers
```

</details>

#### refuses unsupported enum spellings in the row

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Replace each enum column of the valid row with an unsupported spelling
   - Expected: ra_error(source.replace("operation: \"map\"", "operation: \"zip\"")) equals `"collection-registry-operation-unsupported")  # oracle: zip is not an admitte... (full value in folded executable source)`
   - Expected: ra_error(source.replace("receiver: \"array\"", "receiver: \"set\"")) equals `"collection-registry-receiver-unsupported")  # oracle: set is not an admitted... (full value in folded executable source)`
   - Expected: ra_error(source.replace("expected_cost: \"linear\"", "expected_cost: \"cubic\"")) equals `"collection-registry-cost-unsupported")  # oracle: cubic is not an admitted cost`
   - Expected: ra_error(source.replace("cardinality: \"same-as-receiver\"", "cardinality: \"many\"")) equals `"collection-registry-cardinality-unsupported")  # oracle: many is not an admi... (full value in folded executable source)`
   - Expected: ra_error(source.replace("enumeration: \"once\"", "enumeration: \"twice\"")) equals `"collection-registry-enumeration-unsupported")  # oracle: twice is not an adm... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Replace each enum column of the valid row with an unsupported spelling")
val source = ra_source()
expect(ra_error(source.replace("operation: \"map\"", "operation: \"zip\""))).to_equal("collection-registry-operation-unsupported")  # oracle: zip is not an admitted operation
expect(ra_error(source.replace("receiver: \"array\"", "receiver: \"set\""))).to_equal("collection-registry-receiver-unsupported")  # oracle: set is not an admitted receiver
expect(ra_error(source.replace("expected_cost: \"linear\"", "expected_cost: \"cubic\""))).to_equal("collection-registry-cost-unsupported")  # oracle: cubic is not an admitted cost
expect(ra_error(source.replace("cardinality: \"same-as-receiver\"", "cardinality: \"many\""))).to_equal("collection-registry-cardinality-unsupported")  # oracle: many is not an admitted cardinality
expect(ra_error(source.replace("enumeration: \"once\"", "enumeration: \"twice\""))).to_equal("collection-registry-enumeration-unsupported")  # oracle: twice is not an admitted enumeration class
```

</details>

#### refuses cost, key, argument-count, allocation and materialization contradictions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Break cost, key contract, argument count, allocation and materialization consistency one at a time
   - Expected: ra_error(source.replace("worst_cost: \"linear\"", "worst_cost: \"expected-constant\"")) equals `"collection-registry-worst-cost-unproven")  # oracle: a worst case may not be... (full value in folded executable source)`
   - Expected: ra_error(source.replace("worst_cost: \"linear\"", "worst_cost: \"amortized-constant\"")) equals `"collection-registry-worst-cost-unproven")  # oracle: amortized constant is l... (full value in folded executable source)`
   - Expected: ra_error(source.replace("worst_cost: \"linear\"", "worst_cost: \"constant\"")) equals `"collection-registry-cost-contradiction")  # oracle: expected linear cannot h... (full value in folded executable source)`
   - Expected: ra_error(nlogn) equals `"collection-registry-cost-contradiction")  # oracle: expected n-log-n with wo... (full value in folded executable source)`
   - Expected: ra_error(nlogn.replace("worst_cost: \"linear\"", "worst_cost: \"n-log-n\"")) equals `"accepted")  # oracle: matching n-log-n expectation and worst case is consistent`
   - Expected: ra_error(source.replace("key_contract: \"not-keyed\"", "key_contract: \"fuzzy\"")) equals `"collection-registry-key-contract-unsupported")  # oracle: fuzzy is not an ad... (full value in folded executable source)`
   - Expected: ra_error(source.replace("key_contract: \"not-keyed\"", "key_contract: \"equality\"")) equals `"collection-registry-key-contract-contradiction")  # oracle: a non-keyed map ... (full value in folded executable source)`
   - Expected: ra_error(source.replace("operation: \"map\"", "operation: \"contains-lookup\"")) equals `"collection-registry-key-contract-contradiction")  # oracle: a keyed lookup m... (full value in folded executable source)`
   - Expected: ra_error(source.replace("explicit_argument_count: 1", "explicit_argument_count: -2")) equals `"collection-registry-argument-count-invalid")  # oracle: a negative argument ... (full value in folded executable source)`
   - Expected: ra_error(source.replace("allocates: true", "allocates: false")) equals `"collection-registry-allocation-contradiction")  # oracle: allocation unbound... (full value in folded executable source)`
   - Expected: ra_error(source.replace("allocation: \"unbounded\"", "allocation: \"none\"")) equals `"collection-registry-allocation-contradiction")  # oracle: allocation none wi... (full value in folded executable source)`
   - Expected: ra_error(quiet) equals `"collection-registry-materialization-contradiction")  # oracle: materializing... (full value in folded executable source)`
   - Expected: ra_error(quiet.replace("materializes: true", "materializes: false")) equals `"accepted")  # oracle: without materialization a non-allocating map row is co... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Break cost, key contract, argument count, allocation and materialization consistency one at a time")
val source = ra_source()
expect(ra_error(source.replace("worst_cost: \"linear\"", "worst_cost: \"expected-constant\""))).to_equal("collection-registry-worst-cost-unproven")  # oracle: a worst case may not be an expected or amortized claim
expect(ra_error(source.replace("worst_cost: \"linear\"", "worst_cost: \"amortized-constant\""))).to_equal("collection-registry-worst-cost-unproven")  # oracle: amortized constant is likewise not a worst-case bound
expect(ra_error(source.replace("worst_cost: \"linear\"", "worst_cost: \"constant\""))).to_equal("collection-registry-cost-contradiction")  # oracle: expected linear cannot have a constant worst case
val nlogn = source.replace("expected_cost: \"linear\"", "expected_cost: \"n-log-n\"")
expect(ra_error(nlogn)).to_equal("collection-registry-cost-contradiction")  # oracle: expected n-log-n with worst linear is below the expectation
expect(ra_error(nlogn.replace("worst_cost: \"linear\"", "worst_cost: \"n-log-n\""))).to_equal("accepted")  # oracle: matching n-log-n expectation and worst case is consistent
expect(ra_error(source.replace("key_contract: \"not-keyed\"", "key_contract: \"fuzzy\""))).to_equal("collection-registry-key-contract-unsupported")  # oracle: fuzzy is not an admitted key contract
expect(ra_error(source.replace("key_contract: \"not-keyed\"", "key_contract: \"equality\""))).to_equal("collection-registry-key-contract-contradiction")  # oracle: a non-keyed map may not claim an equality key
expect(ra_error(source.replace("operation: \"map\"", "operation: \"contains-lookup\""))).to_equal("collection-registry-key-contract-contradiction")  # oracle: a keyed lookup must name its key contract
expect(ra_error(source.replace("explicit_argument_count: 1", "explicit_argument_count: -2"))).to_equal("collection-registry-argument-count-invalid")  # oracle: a negative argument count is impossible
expect(ra_error(source.replace("allocates: true", "allocates: false"))).to_equal("collection-registry-allocation-contradiction")  # oracle: allocation unbounded with allocates false contradicts itself
expect(ra_error(source.replace("allocation: \"unbounded\"", "allocation: \"none\""))).to_equal("collection-registry-allocation-contradiction")  # oracle: allocation none with allocates true contradicts itself
val quiet = source.replace("allocates: true", "allocates: false").replace("allocation: \"unbounded\"", "allocation: \"none\"")
expect(ra_error(quiet)).to_equal("collection-registry-materialization-contradiction")  # oracle: materializing needs allocation, and this row declares none
expect(ra_error(quiet.replace("materializes: true", "materializes: false"))).to_equal("accepted")  # oracle: without materialization a non-allocating map row is consistent
```

</details>

### collection registry admission: schema decoders

#### decodes every admitted operation, receiver, cost and allocation spelling

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Decode all twelve operation names to their variants
   - Expected: _registry_operation("map").unwrap() equals `HirPerfOperationKind.Map`
   - Expected: _registry_operation("filter").unwrap() equals `HirPerfOperationKind.Filter`
   - Expected: _registry_operation("flat-map").unwrap() equals `HirPerfOperationKind.FlatMap`
   - Expected: _registry_operation("distinct-by").unwrap() equals `HirPerfOperationKind.DistinctBy`
   - Expected: _registry_operation("collect-array").unwrap() equals `HirPerfOperationKind.CollectArray`
   - Expected: _registry_operation("contains-lookup").unwrap() equals `HirPerfOperationKind.ContainsLookup`
   - Expected: _registry_operation("linear-lookup").unwrap() equals `HirPerfOperationKind.LinearLookup`
   - Expected: _registry_operation("indexed-lookup").unwrap() equals `HirPerfOperationKind.IndexedLookup`
   - Expected: _registry_operation("materialize").unwrap() equals `HirPerfOperationKind.Materialize`
   - Expected: _registry_operation("sort").unwrap() equals `HirPerfOperationKind.Sort`
   - Expected: _registry_operation("append").unwrap() equals `HirPerfOperationKind.Append`
   - Expected: _registry_operation("enumerate").unwrap() equals `HirPerfOperationKind.Enumerate)  # oracle: each of the twelve spellings maps ... (full value in folded executable source)`
- Decode the five receivers and five costs to their variants
   - Expected: _registry_receiver("array").unwrap() equals `HirPerfReceiverKind.Array`
   - Expected: _registry_receiver("slice").unwrap() equals `HirPerfReceiverKind.Slice`
   - Expected: _registry_receiver("dict").unwrap() equals `HirPerfReceiverKind.Dict`
   - Expected: _registry_receiver("text").unwrap() equals `HirPerfReceiverKind.Text`
   - Expected: _registry_receiver("tuple").unwrap() equals `HirPerfReceiverKind.Tuple)  # oracle: five receiver spellings, five variants`
   - Expected: _registry_cost("constant").unwrap() equals `HirPerfCostClass.Constant`
   - Expected: _registry_cost("amortized-constant").unwrap() equals `HirPerfCostClass.AmortizedConstant`
   - Expected: _registry_cost("expected-constant").unwrap() equals `HirPerfCostClass.ExpectedConstant`
   - Expected: _registry_cost("linear").unwrap() equals `HirPerfCostClass.LinearReceiver`
   - Expected: _registry_cost("n-log-n").unwrap() equals `HirPerfCostClass.NLogNReceiver)  # oracle: five cost spellings, five variants`
- Decode the four allocation classes to their variants
   - Expected: _registry_allocation("none").unwrap() equals `HirPerfAllocationClass.None`
   - Expected: _registry_allocation("init-only").unwrap() equals `HirPerfAllocationClass.InitOnly`
   - Expected: _registry_allocation("bounded-pool").unwrap() equals `HirPerfAllocationClass.BoundedPool`
   - Expected: _registry_allocation("unbounded").unwrap() equals `HirPerfAllocationClass.Unbounded)  # oracle: four allocation spellings, four ... (full value in folded executable source)`
   - Expected: _registry_operation("zip").unwrap_err() equals `collection-registry-operation-unsupported`
   - Expected: _registry_receiver("set").unwrap_err() equals `collection-registry-receiver-unsupported`
   - Expected: _registry_cost("cubic").unwrap_err() equals `collection-registry-cost-unsupported`
   - Expected: _registry_allocation("heap").unwrap_err() equals `collection-registry-allocation-unsupported`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Decode all twelve operation names to their variants")
expect(_registry_operation("map").unwrap()).to_equal(HirPerfOperationKind.Map)
expect(_registry_operation("filter").unwrap()).to_equal(HirPerfOperationKind.Filter)
expect(_registry_operation("flat-map").unwrap()).to_equal(HirPerfOperationKind.FlatMap)
expect(_registry_operation("distinct-by").unwrap()).to_equal(HirPerfOperationKind.DistinctBy)
expect(_registry_operation("collect-array").unwrap()).to_equal(HirPerfOperationKind.CollectArray)
expect(_registry_operation("contains-lookup").unwrap()).to_equal(HirPerfOperationKind.ContainsLookup)
expect(_registry_operation("linear-lookup").unwrap()).to_equal(HirPerfOperationKind.LinearLookup)
expect(_registry_operation("indexed-lookup").unwrap()).to_equal(HirPerfOperationKind.IndexedLookup)
expect(_registry_operation("materialize").unwrap()).to_equal(HirPerfOperationKind.Materialize)
expect(_registry_operation("sort").unwrap()).to_equal(HirPerfOperationKind.Sort)
expect(_registry_operation("append").unwrap()).to_equal(HirPerfOperationKind.Append)
expect(_registry_operation("enumerate").unwrap()).to_equal(HirPerfOperationKind.Enumerate)  # oracle: each of the twelve spellings maps to its own variant
step("Decode the five receivers and five costs to their variants")
expect(_registry_receiver("array").unwrap()).to_equal(HirPerfReceiverKind.Array)
expect(_registry_receiver("slice").unwrap()).to_equal(HirPerfReceiverKind.Slice)
expect(_registry_receiver("dict").unwrap()).to_equal(HirPerfReceiverKind.Dict)
expect(_registry_receiver("text").unwrap()).to_equal(HirPerfReceiverKind.Text)
expect(_registry_receiver("tuple").unwrap()).to_equal(HirPerfReceiverKind.Tuple)  # oracle: five receiver spellings, five variants
expect(_registry_cost("constant").unwrap()).to_equal(HirPerfCostClass.Constant)
expect(_registry_cost("amortized-constant").unwrap()).to_equal(HirPerfCostClass.AmortizedConstant)
expect(_registry_cost("expected-constant").unwrap()).to_equal(HirPerfCostClass.ExpectedConstant)
expect(_registry_cost("linear").unwrap()).to_equal(HirPerfCostClass.LinearReceiver)
expect(_registry_cost("n-log-n").unwrap()).to_equal(HirPerfCostClass.NLogNReceiver)  # oracle: five cost spellings, five variants
step("Decode the four allocation classes to their variants")
expect(_registry_allocation("none").unwrap()).to_equal(HirPerfAllocationClass.None)
expect(_registry_allocation("init-only").unwrap()).to_equal(HirPerfAllocationClass.InitOnly)
expect(_registry_allocation("bounded-pool").unwrap()).to_equal(HirPerfAllocationClass.BoundedPool)
expect(_registry_allocation("unbounded").unwrap()).to_equal(HirPerfAllocationClass.Unbounded)  # oracle: four allocation spellings, four variants
expect(_registry_operation("zip").unwrap_err()).to_equal("collection-registry-operation-unsupported")
expect(_registry_receiver("set").unwrap_err()).to_equal("collection-registry-receiver-unsupported")
expect(_registry_cost("cubic").unwrap_err()).to_equal("collection-registry-cost-unsupported")
expect(_registry_allocation("heap").unwrap_err()).to_equal("collection-registry-allocation-unsupported")
```

</details>

#### decodes cardinality and enumeration payloads and refuses mismatched sentinels

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Decode exact cardinality with a payload
   - Expected: _registry_cardinality("exact", 3).unwrap() equals `HirPerfCardinality.Exact(3))  # oracle: exact carries its own count`
   - Expected: _registry_cardinality("exact", -4).unwrap_err() equals `"collection-registry-cardinality-invalid")  # oracle: an exact cardinality ca... (full value in folded executable source)`
- Decode relational cardinalities, which must carry the -1 sentinel
   - Expected: _registry_cardinality("same-as-receiver", -1).unwrap() equals `HirPerfCardinality.SameAsReceiver`
   - Expected: _registry_cardinality("at-most-receiver", -1).unwrap() equals `HirPerfCardinality.AtMostReceiver`
   - Expected: _registry_cardinality("product", -1).unwrap() equals `HirPerfCardinality.Product`
   - Expected: _registry_cardinality("product", 2).unwrap_err() equals `"collection-registry-cardinality-invalid")  # oracle: a payload on a relation... (full value in folded executable source)`
- Decode enumeration classes
   - Expected: _registry_enumeration("repeated", 5).unwrap() equals `HirPerfEnumerationClass.Repeated(5))  # oracle: repeated carries its count`
   - Expected: _registry_enumeration("repeated", -3).unwrap_err() equals `"collection-registry-enumeration-invalid")  # oracle: a repeat count cannot b... (full value in folded executable source)`
   - Expected: _registry_enumeration("none", -1).unwrap() equals `HirPerfEnumerationClass.None`
   - Expected: _registry_enumeration("once", -1).unwrap() equals `HirPerfEnumerationClass.Once`
   - Expected: _registry_enumeration("input-dependent", -1).unwrap() equals `HirPerfEnumerationClass.InputDependent`
   - Expected: _registry_enumeration("once", 2).unwrap_err() equals `"collection-registry-enumeration-invalid")  # oracle: a payload on a non-repe... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Decode exact cardinality with a payload")
expect(_registry_cardinality("exact", 3).unwrap()).to_equal(HirPerfCardinality.Exact(3))  # oracle: exact carries its own count
expect(_registry_cardinality("exact", -4).unwrap_err()).to_equal("collection-registry-cardinality-invalid")  # oracle: an exact cardinality cannot be negative
step("Decode relational cardinalities, which must carry the -1 sentinel")
expect(_registry_cardinality("same-as-receiver", -1).unwrap()).to_equal(HirPerfCardinality.SameAsReceiver)
expect(_registry_cardinality("at-most-receiver", -1).unwrap()).to_equal(HirPerfCardinality.AtMostReceiver)
expect(_registry_cardinality("product", -1).unwrap()).to_equal(HirPerfCardinality.Product)
expect(_registry_cardinality("product", 2).unwrap_err()).to_equal("collection-registry-cardinality-invalid")  # oracle: a payload on a relational cardinality is invalid
step("Decode enumeration classes")
expect(_registry_enumeration("repeated", 5).unwrap()).to_equal(HirPerfEnumerationClass.Repeated(5))  # oracle: repeated carries its count
expect(_registry_enumeration("repeated", -3).unwrap_err()).to_equal("collection-registry-enumeration-invalid")  # oracle: a repeat count cannot be negative
expect(_registry_enumeration("none", -1).unwrap()).to_equal(HirPerfEnumerationClass.None)
expect(_registry_enumeration("once", -1).unwrap()).to_equal(HirPerfEnumerationClass.Once)
expect(_registry_enumeration("input-dependent", -1).unwrap()).to_equal(HirPerfEnumerationClass.InputDependent)
expect(_registry_enumeration("once", 2).unwrap_err()).to_equal("collection-registry-enumeration-invalid")  # oracle: a payload on a non-repeated class is invalid
```

</details>

#### keeps field readers closed and row identity length-prefixed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read fields from a non-object value
   - Expected: _registry_fields(SdnValue.Null, ["a"]).unwrap_err() equals `"collection-registry-object-required")  # oracle: only objects have fields`
- Compare two rows whose joined text would collide without length prefixes
   - Expected: _registry_row_identity(left) == _registry_row_identity(right) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Read fields from a non-object value")
expect(_registry_fields(SdnValue.Null, ["a"]).unwrap_err()).to_equal("collection-registry-object-required")  # oracle: only objects have fields
step("Compare two rows whose joined text would collide without length prefixes")
val snapshot = collection_registry_parse(ra_source()).unwrap()
var left = snapshot.rows[0]
var right = snapshot.rows[0]
left.provenance = "ab"
left.evidence_receipt = "c"
right.provenance = "a"
right.evidence_receipt = "bc"
expect(_registry_row_identity(left) == _registry_row_identity(right)).to_equal(false)  # oracle: "ab"+"c" and "a"+"bc" differ only through the length prefixes
```

</details>

### collection registry admission: binding rows to resolved symbols

#### refuses bindings beyond 4096 entries in both binding entry points

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind 4097 and then 4096 copies of one binding through both entry points
   - Expected: ra_bind_error(snapshot, many) equals `"collection-registry-binding-count-invalid")  # oracle: 4097 is one past the ... (full value in folded executable source)`
   - Expected: ra_modules_error(snapshot, many) equals `"collection-registry-binding-count-invalid")  # oracle: the module-batch entr... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, many) equals `"collection-registry-binding-duplicate")  # oracle: 4096 bindings pass the bo... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-012
step("Bind 4097 and then 4096 copies of one binding through both entry points")
val snapshot = collection_registry_parse(ra_source()).unwrap()
val binding = ra_binding(snapshot)
var many: [CollectionRegistryBindingV1] = []
var index = 0
while index < 4097:
    many.push(binding)
    index = index + 1
expect(ra_bind_error(snapshot, many)).to_equal("collection-registry-binding-count-invalid")  # oracle: 4097 is one past the 4096 limit
expect(ra_modules_error(snapshot, many)).to_equal("collection-registry-binding-count-invalid")  # oracle: the module-batch entry applies the same bound
many.pop()
expect(ra_bind_error(snapshot, many)).to_equal("collection-registry-binding-duplicate")  # oracle: 4096 bindings pass the bound and then collide on the repeated symbol
```

</details>

#### refuses forged snapshots field by field before consuming any binding

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Forge each cached snapshot field in turn and bind
   - Expected: ra_bind_error(forged, [binding]) equals `"collection-registry-snapshot-mismatch")  # oracle: the cached schema differs... (full value in folded executable source)`
   - Expected: ra_bind_error(forged, [binding]) equals `"collection-registry-snapshot-mismatch")  # oracle: the cached metadata versi... (full value in folded executable source)`
   - Expected: ra_bind_error(forged, [binding]) equals `"collection-registry-snapshot-mismatch")  # oracle: the cached digest differs... (full value in folded executable source)`
   - Expected: ra_bind_error(forged, [binding]) equals `"collection-registry-snapshot-mismatch")  # oracle: zero cached rows against ... (full value in folded executable source)`
   - Expected: ra_bind_error(forged, [binding]) equals `"collection-registry-snapshot-row-mismatch")  # oracle: counts match but the ... (full value in folded executable source)`
   - Expected: ra_bind_error(forged, [binding]) equals `"collection-registry-field-set-invalid")  # oracle: a source that no longer p... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-012
step("Forge each cached snapshot field in turn and bind")
val original = collection_registry_parse(ra_source()).unwrap()
val binding = ra_binding(original)
var forged = collection_registry_parse(ra_source()).unwrap()
forged.schema_version = "other"
expect(ra_bind_error(forged, [binding])).to_equal("collection-registry-snapshot-mismatch")  # oracle: the cached schema differs from the reparsed source
forged = collection_registry_parse(ra_source()).unwrap()
forged.metadata_version = "other"
expect(ra_bind_error(forged, [binding])).to_equal("collection-registry-snapshot-mismatch")  # oracle: the cached metadata version differs from the reparsed source
forged = collection_registry_parse(ra_source()).unwrap()
forged.source_digest = "0000"
expect(ra_bind_error(forged, [binding])).to_equal("collection-registry-snapshot-mismatch")  # oracle: the cached digest differs from the sha256 of the source
forged = collection_registry_parse(ra_source()).unwrap()
forged.rows = []
expect(ra_bind_error(forged, [binding])).to_equal("collection-registry-snapshot-mismatch")  # oracle: zero cached rows against one reparsed row
forged = collection_registry_parse(ra_source()).unwrap()
forged.rows[0].provenance = "tampered"
expect(ra_bind_error(forged, [binding])).to_equal("collection-registry-snapshot-row-mismatch")  # oracle: counts match but the row identity differs
forged = collection_registry_parse(ra_source()).unwrap()
forged.source_text = "schema_version: nope\n"
expect(ra_bind_error(forged, [binding])).to_equal("collection-registry-field-set-invalid")  # oracle: a source that no longer parses is refused with the parser's own code
```

</details>

#### refuses each binding field that disagrees with its registry row

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Corrupt one binding field at a time against the valid row and bind
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-module-missing")  # oracle: a blank module path ... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-symbol-invalid")  # oracle: symbol ids are non-n... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-version-mismatch")  # oracle: binding was author... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-version-mismatch")  # oracle: binding was author... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-operation-unknown")  # oracle: no row has that s... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-receiver-mismatch")  # oracle: the row declares ... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-signature-mismatch")  # oracle: the fingerprint ... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-backend-mismatch")  # oracle: the row lists only... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [binding]) equals `"collection-registry-binding-receipt-mismatch")  # oracle: the receipt differ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Corrupt one binding field at a time against the valid row and bind")
val snapshot = collection_registry_parse(ra_source()).unwrap()
var binding = ra_binding(snapshot)
binding.module_path = "   "
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-module-missing")  # oracle: a blank module path has no owner
binding = ra_binding(snapshot)
binding.symbol_id = -5
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-symbol-invalid")  # oracle: symbol ids are non-negative
binding = ra_binding(snapshot)
binding.metadata_version = "old"
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-version-mismatch")  # oracle: binding was authored against another metadata version
binding = ra_binding(snapshot)
binding.source_digest = "forged"
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-version-mismatch")  # oracle: binding was authored against another source digest
binding = ra_binding(snapshot)
binding.stable_name = "fixture.array.unknown"
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-operation-unknown")  # oracle: no row has that stable name
binding = ra_binding(snapshot)
binding.receiver = HirPerfReceiverKind.Dict
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-receiver-mismatch")  # oracle: the row declares an array receiver
binding = ra_binding(snapshot)
binding.signature_fingerprint = "other"
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-signature-mismatch")  # oracle: the fingerprint differs from the row
binding = ra_binding(snapshot)
binding.backend = "llvm"
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-backend-mismatch")  # oracle: the row lists only interpreter and native
binding = ra_binding(snapshot)
binding.evidence_receipt = "forged"
expect(ra_bind_error(snapshot, [binding])).to_equal("collection-registry-binding-receipt-mismatch")  # oracle: the receipt differs from the row
```

</details>

#### refuses a second binding that reuses the symbol or the operation name

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind a second operation or a second symbol that collides with the first
   - Expected: snapshot.rows.len() equals `2)  # oracle: the fixture holds exactly the map row and the filter row`
   - Expected: ra_bind_error(snapshot, [first, other_name]) equals `"collection-registry-binding-duplicate")  # oracle: two different operations ... (full value in folded executable source)`
   - Expected: ra_bind_error(snapshot, [first, other_name]) equals `"accepted")  # oracle: distinct symbols and operations are admitted together`
   - Expected: ra_bind_error(snapshot, [first, same_name]) equals `"collection-registry-binding-duplicate")  # oracle: one operation may not be ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Bind a second operation or a second symbol that collides with the first")
val two_rows = ra_source() + ra_second_row()
val snapshot = collection_registry_parse(two_rows).unwrap()
expect(snapshot.rows.len()).to_equal(2)  # oracle: the fixture holds exactly the map row and the filter row
val first = ra_binding(snapshot)
var other_name = first
other_name.stable_name = "fixture.array.filter"
other_name.signature_fingerprint = "fixture-array-filter-signature"
other_name.backend = "interpreter"
other_name.evidence_receipt = "fixture-receipt-filter"
expect(ra_bind_error(snapshot, [first, other_name])).to_equal("collection-registry-binding-duplicate")  # oracle: two different operations may not share symbol 42
other_name.symbol_id = 43
expect(ra_bind_error(snapshot, [first, other_name])).to_equal("accepted")  # oracle: distinct symbols and operations are admitted together
var same_name = first
same_name.symbol_id = 43
expect(ra_bind_error(snapshot, [first, same_name])).to_equal("collection-registry-binding-duplicate")  # oracle: one operation may not be bound to two symbols
```

</details>

#### refuses duplicate stable names across two rows that differ only in later fields

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse two well-formed rows that share one stable name
   - Expected: ra_error(ra_source() + renamed) equals `"collection-registry-operation-duplicate")  # oracle: two well-formed rows wi... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Parse two well-formed rows that share one stable name")
val renamed = ra_second_row().replace("fixture.array.filter", "fixture.array.map")
expect(ra_error(ra_source() + renamed)).to_equal("collection-registry-operation-duplicate")  # oracle: two well-formed rows with the same stable name collide in the name index
```

</details>

#### groups bindings by module and rejects blank module paths in the batch entry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind a blank-owner binding, then bindings from two modules, then a forged snapshot through the batch entry
   - Expected: ra_modules_error(snapshot, [blank]) equals `"collection-registry-binding-module-missing")  # oracle: an ownerless binding... (full value in folded executable source)`
   - Expected: grouped.len() equals `2)  # oracle: two distinct module paths yield two registries`
   - Expected: ra_modules_error(snapshot, [first, second_symbol]) equals `"collection-registry-binding-duplicate")  # oracle: inside one module the ope... (full value in folded executable source)`
   - Expected: ra_modules_error(forged, [first]) equals `"collection-registry-snapshot-mismatch")  # oracle: the batch entry revalidat... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-012
step("Bind a blank-owner binding, then bindings from two modules, then a forged snapshot through the batch entry")
val snapshot = collection_registry_parse(ra_source()).unwrap()
val first = ra_binding(snapshot)
var blank = first
blank.module_path = ""
expect(ra_modules_error(snapshot, [blank])).to_equal("collection-registry-binding-module-missing")  # oracle: an ownerless binding cannot be grouped
var elsewhere = first
elsewhere.module_path = "other/module.spl"
val grouped = collection_registry_bind_modules(snapshot, [first, elsewhere]).unwrap()
expect(grouped.len()).to_equal(2)  # oracle: two distinct module paths yield two registries
var second_symbol = first
second_symbol.symbol_id = 7
second_symbol.stable_name = "fixture.array.map"
expect(ra_modules_error(snapshot, [first, second_symbol])).to_equal("collection-registry-binding-duplicate")  # oracle: inside one module the operation name may be bound once
var forged = collection_registry_parse(ra_source()).unwrap()
forged.rows = []
expect(ra_modules_error(forged, [first])).to_equal("collection-registry-snapshot-mismatch")  # oracle: the batch entry revalidates the snapshot too
```

</details>

#### keeps every parser-admitted row registerable without a post-register check

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind a row of every operation kind and confirm the registry never self-reports an error
   - Expected: registry.is_structurally_valid() is true
   - Expected: registry.errors.len() equals `0)  # oracle: a valid registry has recorded no error`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Bind a row of every operation kind and confirm the registry never self-reports an error")
val snapshot = collection_registry_parse(ra_source() + ra_second_row()).unwrap()
val registry = collection_registry_bind(snapshot, [ra_binding(snapshot)]).unwrap()
expect(registry.is_structurally_valid()).to_equal(true)  # oracle: any row the parser admits satisfies register, so bind needs no post-register validity check
expect(registry.errors.len()).to_equal(0)  # oracle: a valid registry has recorded no error
```

</details>

### collection registry admission: single-owner bind

#### refuses one bind call that mixes two module owners

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bind two bindings from different modules through the single-owner entry
   - Expected: ra_bind_error(snapshot, [first, other]) equals `"collection-registry-binding-module-mismatch")  # oracle: symbol ids are modu... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Bind two bindings from different modules through the single-owner entry")
val snapshot = collection_registry_parse(ra_source()).unwrap()
val first = ra_binding(snapshot)
var other = first
other.module_path = "other/module.spl"
other.symbol_id = 43
expect(ra_bind_error(snapshot, [first, other])).to_equal("collection-registry-binding-module-mismatch")  # oracle: symbol ids are module-local, so one registry may have exactly one owner
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 21 |
| Active scenarios | 21 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-009`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `0c7e97a1357c9379c5bc2adac1987190dbc1aecfc0fbeae6784628e900d0ea66`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `0c7e97a1357c9379c5bc2adac1987190dbc1aecfc0fbeae6784628e900d0ea66`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `0c7e97a1357c9379c5bc2adac1987190dbc1aecfc0fbeae6784628e900d0ea66`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/perf_facts_registry_admission_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_facts_registry_admission_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_facts_registry_admission_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
