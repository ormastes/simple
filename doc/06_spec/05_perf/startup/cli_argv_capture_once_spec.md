# CLI startup argv capture once

Manual acceptance contract — executable owner:
`test/05_perf/startup/cli_argv_capture_once_spec.spl`.

| Requirement | Scenario | Observable structural assertion |
|---|---|---|
| REQ-CLI-ARGV-01 | Reuse root argv | Capture precedes JSON classification and the same value reaches dispatch. |
| REQ-CLI-ARGV-01 | Empty versus absent argv | Existing wrapper selects fresh capture; prepared route selects the snapshot regardless of length. K1 policy validation still precedes static route evaluation. |
| REQ-CLI-ARGV-02 | Native worker snapshot | Non-interpreter mode and exact marker guard precede raw read, existing allowlist, source admission and worker invocation. |

The new executable source-contract scenarios are authored; integrated execution
requires an admitted current native host compiler. This manual is not generated
execution evidence. See the qualification plan for actual binary tests and metrics.
