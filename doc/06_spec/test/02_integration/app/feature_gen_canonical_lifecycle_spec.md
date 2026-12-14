# Canonical feature-gen CLI scenarios

**Executable source:** `test/02_integration/app/feature_gen_canonical_lifecycle_spec.spl`.
Run the selected self-hosted runtime with this spec; fixtures use isolated
output directories and do not modify the canonical workflow database.

| Scenario | Operator action and required result |
|---|---|
| Canonical lifecycle and intake | Generate reports from two open items (proposed and accepted), one unknown valid item and one invalid closed item. Verify 3 valid records, 2 open, 1 review, 0 closed; intake and raw history survive, colliding group basenames have distinct linked pages, and the source file is unchanged. |
| Alternate input protection | Pass an alternate `--db` with no `--output`. The command must fail with exit 2 before writing reports. |
| Duplicate intake | Append a duplicate intake ID. The command must fail without producing a lifecycle report. |
| Schema mismatch | Replace the workflow table header with an incompatible layout. The command must fail instead of treating positional columns as canonical status. |

The Windows capped bootstrap seed is used only for diagnostic execution; it is not native self-hosted qualification.
