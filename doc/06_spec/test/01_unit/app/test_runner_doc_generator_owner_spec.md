# Test runner documentation owner scenarios

**Executable source:** `test/01_unit/app/test_runner_doc_generator_owner_spec.spl`.
This manual follows the four current SSpec examples; it is not an assertion of native execution.

| Scenario | Operator steps and expected result |
|---|---|
| Concrete IO owners | Read the shipped Stage4 module; confirm typed file and directory owners and no legacy `std.io` import. |
| Nested atomic report | Create a process-scoped temporary nested directory, write the report, and read back identical bytes. |
| Atomic replacement | Write old content, replace it, and read only the new bytes. |
| Separate feature evidence | Create an isolated canonical workflow page, resolve the shared test evidence path, write the observation, and prove the workflow page stays unchanged. Verify both generator sources use the shared evidence destination. |

All four examples passed on the capped Windows bootstrap seed diagnostic.
The native self-hosted receipt remains outstanding.
