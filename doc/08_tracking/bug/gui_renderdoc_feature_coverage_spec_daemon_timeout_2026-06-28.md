# GUI RenderDoc feature coverage status spec: 10 of 32 examples fail (filed as a daemon timeout)

## Triage note 2026-09-13 — could not verify: the spec runner is broken on this host
- **measured** (Windows Rust seed v1.0.0-rc.1): `bin/simple test` is non-functional here — a 3-line 1-assertion spec returns in under a second with `WARNING: test daemon unavailable; running directly`, `error: test-runner: code -1 (process_run_bounded killed the child at its budget)` and a false `reason=outer-bound-timeout budget_ms=930000`. Seven real specs produced byte-identical verdicts.
- **inferred**: every runner-behaviour claim in this entry (example counts, PASS/FAIL bookkeeping, daemon timeouts) is therefore unverifiable here; a green or red from this host would be meaningless either way.
- **inferred**: left OPEN, not stale — the referenced spec files all still exist.

Date: 2026-06-28
Status: open — the timeout no longer occurs; the status spec runs to the end with 10 of 32 examples failing (2026-12-23, see `doc/08_tracking/evidence/vpclean_l9_2026-12-23.md`)
Owner: rendering verification lane

## Summary

`test/03_system/check/gui_renderdoc_feature_coverage_status_spec.spl` timed out
under the SPipe test daemon during a focused verification pass for Electron
RenderDoc launch diagnostics.

## Evidence

Command:

```sh
SIMPLE_LIB=src bin/simple test \
  test/03_system/check/gui_renderdoc_feature_coverage_status_spec.spl \
  --mode=interpreter --clean --fail-fast
```

Observed output:

```text
ERROR: test daemon timed out: test/03_system/check/gui_renderdoc_feature_coverage_status_spec.spl
```

The same verification pass showed:

- `test/03_system/check/renderdoc_electron_html_gate_spec.spl`: PASS, 11 examples.
- `scripts/check/check-gui-renderdoc-feature-coverage-status.shs`: completed
  and forwarded the Electron gate launch fields plus GPU process exit fields.
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: PASS.

## Impact

The script-level aggregate evidence is available, but repeated nested gate
setup in the SSpec wrapper made the full spec unreliable on this host.

## Next Step

`scripts/check/check-gui-renderdoc-feature-coverage-status.shs` now enables its
fingerprinted nested-gate cache by default under
`build/gui-renderdoc-feature-coverage-static-cache`. The wrapper itself was
measured at about 1.4 seconds on this host after the cache change, so the
remaining timeout belongs to the historical exhaustive SSpec matrix profile, not
to the aggregate wrapper.

`test/03_system/check/gui_renderdoc_feature_coverage_fast_gate_spec.spl` is the
intended bounded normal-lane check for the wrapper contract, but it is still not
fully reliable under the current test daemon. It passed once with 1 example in
`45026ms`, then timed out in a later focused run after Electron launch metadata
forwarding was added.

The direct wrapper remains usable verification evidence. On 2026-06-28 it
completed in about `25.60s` and emitted:

- `electron_renderdoc_gate_launch_metadata_status=missing`
- `electron_renderdoc_gate_launch_metadata_reason=missing-launch-exit-metadata`
- `gui_widget_renderdoc_goal_electron_gate_launch_metadata_status=missing`
- `gui_widget_renderdoc_goal_electron_gate_launch_metadata_reason=missing-launch-exit-metadata`

The exhaustive matrix spec still requires either a long timeout profile, as
documented in
`doc/09_report/gui_renderdoc_aggregate_sspec_perf_2026-06-25.md`, or future
sharding into smaller scenario files. The fast gate also needs sharding or a
daemon timeout classification fix before it can be treated as always-green
release evidence.

Follow-up evidence: removing the fast gate's explicit deletion of
`build/gui-renderdoc-feature-coverage-static-cache` was not sufficient to make
the SSpec reliable under the current daemon; the focused fast-gate SSpec still
timed out. Keep the cache-preserving behavior because it avoids deliberate cold
nested-gate refreshes, but do not claim the SSpec timeout is fixed until the
gate is split further or the daemon profile is corrected.

## Triage note 2026-11-25 (p3-bav lane) — still unverifiable on this host

- **measured** (Windows tracked Rust seed v1.0.0-rc.1, `bin/simple.exe`): the
  spec runner is still non-functional here, now failing even earlier than the
  2026-09-13 note — `SIMPLE_LIB=src bin/simple.exe test <any spec>
  --mode=interpreter` aborts at load with `error: semantic:
  src/app/test_runner_new/test_runner_client.spl:9:1: unknown decorator
  '@representation_boundary'` before any daemon/timeout behavior is reached.
- **inferred**: the daemon-timeout and fast-gate-reliability claims in this
  entry remain unverifiable on a seed-only host; the sharding / long-profile
  decision stays with the rendering verification lane. No change made.

## Update 2026-11-29 (Lane 2C vp-linux-scripts)

Verified on Linux aarch64 (`NVIDIA GB10`, Rust seed `f43f68c218e`) in both daemon and direct modes:
- `test/03_system/check/gui_renderdoc_feature_coverage_fast_gate_spec.spl` (`--mode=interpreter --clean --fail-fast`):
  - Daemon mode: no timeout (~12s); `1 total, 0 passed, 1 failed` (`expected 1 to equal 0`).
  - Direct mode (`SIMPLE_BINARY=.../bin/simple`): `1 total, 0 passed, 1 failed` (`expected 1 to equal 0`).
- `test/03_system/check/gui_renderdoc_feature_coverage_status_spec.spl` (`--mode=interpreter --clean --fail-fast`):
  - Daemon mode: no timeout (finished in `44.289s`); `32 total, 0 passed, 32 failed`.
  - Direct mode (`SIMPLE_BINARY=.../bin/simple`): `32 total, 0 passed, 32 failed`.
- Backing wrapper (`BUILD_DIR=build/test-gui-renderdoc-feature-coverage-fast REPORT_PATH=build/test-gui-renderdoc-feature-coverage-fast/report.md GUI_RENDERDOC_AGGREGATE_PRINT_ENV=0 sh scripts/check/check-gui-renderdoc-feature-coverage-status.shs`): exit 1 with `gui_renderdoc_feature_coverage_status=fail`, `gui_renderdoc_feature_coverage_reason=missing-behavior-evidence` (HTML/CSS SSpec `behavior.env` absent), and `blocked_completion_gate_count=17` (missing RenderDoc/Electron/Chrome/4K/8K artifacts).
- Daemon timeout did not reproduce on Linux, but both specs fail on missing behavior evidence / blocked platform artifacts and run on the Rust seed. Status stays `open`.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`): `test/03_system/check/gui_renderdoc_feature_coverage_fast_gate_spec.spl` -> `1 total, 1 passed, 0 failed` (`SIMPLE_BIN` bypasses daemon).
- `gui_renderdoc_feature_coverage_status_spec.spl` remains blocked on RenderDoc/Electron/Chrome/4K/8K artifacts and trusted-runner behavior evidence (`check-html-css-sspec-traceability.shs` `evidence-blocked`). Status stays `open`.
