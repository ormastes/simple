# Feature Request Rows Specification

> <details>

<!-- sdn-diagram:id=feature_request_rows_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=feature_request_rows_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

feature_request_rows_spec -> std
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=feature_request_rows_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

## Scenario manual

**Executable source:** `test/01_unit/lib/database/feature_request_rows_spec.spl`.
Run the selected self-hosted runtime with `simple test` and this exact spec.
This manual refresh describes the current source; it is not a native-run receipt.

| Scenario | Operation and expected result |
|---|---|
| Quote comma-containing descriptions | Build the 27-column row with a comma in its description. The quoted description and ID survive, the status is `open`, priority is `P1`, and validity is true. |
| Preserve intake and register once | Insert a new request into the named features table with an existing accepted intake row. The new primary row is open and its intake is proposed; the prior intake row is unchanged. Reapplying returns identical bytes. |
| Reject missing features table | Supply only an unrelated table. No workflow row is returned for publication. |
| Reject non-workflow schema | Supply a three-column feature table instead of the canonical workflow layout. The writer fails closed without modifying it. |

## Evidence

The focused Windows capped bootstrap-seed diagnostic executed four examples,
all passed. This is diagnostic evidence, not native self-hosted qualification.
