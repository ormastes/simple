# Whole-Test Phase 4 CLI Handoff & Windows Failure-Log Staging

> Verifies Gate 1 release-engineering guarantees for Simple 1.0 production

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Whole-Test Phase 4 CLI Handoff & Windows Failure-Log Staging

Verifies Gate 1 release-engineering guarantees for Simple 1.0 production

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-001 |
| Category | Release Engineering |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/whole_test_cli_handoff_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies Gate 1 release-engineering guarantees for Simple 1.0 production
readiness: whole-repository test lanes resolve one attested Phase 4+ full CLI
per candidate (preserving the Phase >= 3 producer floor), fail closed on
Stage 3 bootstrap-only and digest-mismatched binaries, emit structured blocked
SDN receipts (`executed: 0`) when prerequisites are absent, and stage Windows
strict-bootstrap failure logs into an SDN-manifested bundle before upload.
Audience: release engineering, CI, and bootstrap maintainers.

## Operator workflow
```bash
sh scripts/check/run-whole-test-lanes.shs --selftest
bin/simple test test/03_system/app/release/feature/whole_test_cli_handoff_spec.spl
```

## Compatibility and limitations
Runs on any POSIX host with `sh` and `sha256sum`/`shasum`; exercises isolated
mock Phase 2, Phase 3, and Phase 4 CLI fixtures without touching live CI runners.

## Verification guidance and troubleshooting
A RED failure identifies which fail-closed contract (phase floor, CLI digest
match, count capture, blocked receipt, or Windows failure-log staging) regressed.

## Scenarios

### Whole-test Phase 4 CLI handoff and Windows log collection

#### single attested Phase 4 CLI handoff

#### passes the full fail-closed runner selftest including digest verification, count capture, and blocked receipts

- Run scripts/check/run-whole-test-lanes.shs --selftest
- Verify the fail-closed selftest covers unit and sspec receipts
   - Expected: rc equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run scripts/check/run-whole-test-lanes.shs --selftest")
val (out, err, rc) = process_run("sh", ["scripts/check/run-whole-test-lanes.shs", "--selftest"])
step("Verify the fail-closed selftest covers unit and sspec receipts")
expect(rc).to_equal(0)
expect(out).to_contain("PASS — run-whole-test-lanes selftest verified")
expect(out).to_contain("including unit and sspec receipt validation")
```

</details>

#### distributes one attested Phase 4 CLI artifact from resolve-phase4-cli to all four lanes

- Read .github/workflows/whole-test-lanes.yml
- Verify single upstream resolve-phase4-cli job, digest handoff, and blocked receipt path


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read .github/workflows/whole-test-lanes.yml")
val wf = file_read(".github/workflows/whole-test-lanes.yml")
step("Verify single upstream resolve-phase4-cli job, digest handoff, and blocked receipt path")
expect(wf).to_contain("resolve-phase4-cli:")
expect(wf).to_contain("needs: resolve-phase4-cli")
expect(wf).to_contain("--cli-digest")
expect(wf).to_contain("--producer-phase")
expect(wf).to_contain("--producer-digest")
expect(wf).to_contain("--write-blocked-receipt")
```

</details>

#### Windows strict bootstrap failure-log staging

#### stages actual bootstrap logs into an SDN-manifested failure bundle before artifact upload

- Read .github/workflows/windows-build.yml
- Verify staged failure log collection across bootstrap, stage2, and stage3 logs


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read .github/workflows/windows-build.yml")
val win_wf = file_read(".github/workflows/windows-build.yml")
step("Verify staged failure log collection across bootstrap, stage2, and stage3 logs")
expect(win_wf).to_contain("Stage strict bootstrap failure logs")
expect(win_wf).to_contain("failure-log-manifest.sdn")
expect(win_wf).to_contain("build/bootstrap/stage2/*/*.log")
expect(win_wf).to_contain("build/bootstrap/stage3/*/*.log")
expect(win_wf).to_contain("if-no-files-found: warn")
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
