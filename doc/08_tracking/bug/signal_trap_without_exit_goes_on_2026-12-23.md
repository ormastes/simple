# A check script that is stopped by a signal can go on and print PASS

**Status:** fixed (2026-12-27). `scripts/build/build-carbon-libs.shs`, `scripts/check/check-push-must-pass.shs`, and all 101 manifest check scripts listed below now exit with signal-specific non-zero codes (`129`/`130`/`143`) on HUP/INT/TERM instead of continuing past cleanup.

`trap "rm -rf '$dir'" EXIT INT TERM` removes the work directory on a signal and does not end the script. The shell
goes on with the next command, without its files.

Seen on 2026-12-23 at 12:59 under load: `build-carbon-libs.shs --check-versions` was stopped by `timeout`, deleted its
plan, counted nothing and printed `PASS —  pack(s) verified (rebuild= relink_only=, ...)`. The script ended with 0.

## Repaired

All six functions with this trap in `build-carbon-libs.shs` use `cleanup_on_exit`: HUP, INT and TERM end the script with
129, 130 and 143. `--check-versions` reports an ERROR when the plan has no packs.

Proof: `--selftest` case 5b sends TERM while the plan is counted. With the old trap it fails, with the new one the
script ends with 143 and prints no PASS. `test/01_unit/scripts/build_carbon_libs_test.shs` runs the selftest.

## Why the others stay

`timeout` returns 124 when it stopped the command, whatever the command returned (without `--preserve-status`). A caller
that reads the exit code is not fooled; only a reader of the printed line is. Both gate runners read the exit code:

- `scripts/check/check-push-must-pass.shs`, `run_push_gate`: 124 and 137 are an ERROR "its verdict is UNKNOWN, not a
  pass". The only PASS line it compares, in the release promotion, is read after the exit code was found to be 0.
- `scripts/check/run-gate-tier.shs`: a row passes only if `wait` returns 0. A row killed at the budget is recorded as
  `error`, whatever it returned.

What is left: a script that gets the signal by another way than `timeout` or these runners, and a person who reads the
last line only.

## Count

Static search on release/1.0.0 in the tracked `.shs` and `.sh` files of `scripts/check` and `scripts/build`. Counted is a
`trap` for HUP, INT or TERM whose body, and the functions it calls in the same file, contain no `exit`, in a file that
contains the word PASS after the trap. Without the carbon script: 572 places in 508 files. 208 of these files have no
`set -e`, which would mostly end the script when the running command is killed. 101 of those are named in
`config/check/must_check_gates.sdn`. No signal was sent to any of them, so it is not proven for a single file that it
prints PASS.

The 101 files:

- `scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs`
- `scripts/check/bootstrap_compiler_ceiling_transport_test.shs`
- `scripts/check/bootstrap_compiler_headroom_test.shs`
- `scripts/check/check-allocation-registry-churn.shs`
- `scripts/check/check-aot-failure-speaks.shs`
- `scripts/check/check-backend-plugin-produced-exports.shs`
- `scripts/check/check-bootstrap-channel-host-selection.shs`
- `scripts/check/check-bootstrap-compat-link-no-privilege.shs`
- `scripts/check/check-bootstrap-deploy-generation-authority-contract.shs`
- `scripts/check/check-bootstrap-fd-identity.shs`
- `scripts/check/check-bootstrap-must-pass.shs`
- `scripts/check/check-bootstrap-native-command-alias.shs`
- `scripts/check/check-bootstrap-phase-collect-failures.shs`
- `scripts/check/check-bootstrap-phase4-module-collection.shs`
- `scripts/check/check-bootstrap-progress-watch.shs`
- `scripts/check/check-bootstrap-unified-scripts-contract.shs`
- `scripts/check/check-cache-identity-formal-proofs.shs`
- `scripts/check/check-called-but-undefined-functions.shs`
- `scripts/check/check-caret-suite-bootstrap.shs`
- `scripts/check/check-cli-load-trace.shs`
- `scripts/check/check-committed-control-materialization.shs`
- `scripts/check/check-compiler-app-unit-graph.shs`
- `scripts/check/check-cross-target-link.shs`
- `scripts/check/check-cross-unit-user-to-text-not-hijacked.shs`
- `scripts/check/check-ctype-benchmark-enforcement.shs`
- `scripts/check/check-deployed-closure-dedup.shs`
- `scripts/check/check-deployed-simple-runnable.shs`
- `scripts/check/check-electron-simple-web-layout-render-lane-selftest.shs`
- `scripts/check/check-entry-closure-ratchet.shs`
- `scripts/check/check-entry-startup-baseline.shs`
- `scripts/check/check-external-must-check-receipt.shs`
- `scripts/check/check-font-catalog-pointer-release-perf.shs`
- `scripts/check/check-freebsd-phase2-test-runner-contract.shs`
- `scripts/check/check-hosted-rust-peer-weak-owner.shs`
- `scripts/check/check-interpreter-module-owners.shs`
- `scripts/check/check-jit-runtime-symbol-manifest.shs`
- `scripts/check/check-lib-unit-graph.shs`
- `scripts/check/check-linked-tombstone-refs.shs`
- `scripts/check/check-linux-cgroup-events-parser.shs`
- `scripts/check/check-linux-phase2-test-runner-contract.shs`
- `scripts/check/check-llm-acceptance-trial.shs`
- `scripts/check/check-memory-deallocation-ownership.shs`
- `scripts/check/check-module-decision-coverage.shs`
- `scripts/check/check-native-build-entry-memory-budget.shs`
- `scripts/check/check-native-smoke-fixture.shs`
- `scripts/check/check-native-text-abi-and-binary-read.shs`
- `scripts/check/check-native-text-to-i64-parses.shs`
- `scripts/check/check-no-conflict-markers-push.shs`
- `scripts/check/check-no-conflict-tree-push.shs`
- `scripts/check/check-no-direct-rt.shs`
- `scripts/check/check-no-mock-file-system-io.shs`
- `scripts/check/check-no-new-symlinks-push.shs`
- `scripts/check/check-no-single-quoted-raw-string.shs`
- `scripts/check/check-no-stale-snapshot-rewind.shs`
- `scripts/check/check-non-optional-nil-return.shs`
- `scripts/check/check-parser-source-global-ratchet.shs`
- `scripts/check/check-plan-acceptance-swept.shs`
- `scripts/check/check-poll-unwrap-bl-edges.shs`
- `scripts/check/check-private-import-baseline.shs`
- `scripts/check/check-process-v4-group-admission.shs`
- `scripts/check/check-real-backend-provider-linux.shs`
- `scripts/check/check-requalification-control-state.shs`
- `scripts/check/check-riscv-text-eq-any.shs`
- `scripts/check/check-rt-dual-implementation-ratchet.shs`
- `scripts/check/check-rt-free-abi.shs`
- `scripts/check/check-runnable-probes.shs`
- `scripts/check/check-runtime-no-duplicate-rt-symbols.shs`
- `scripts/check/check-runtime-source-list-parity.shs`
- `scripts/check/check-scv-inventory-resource-profile.shs`
- `scripts/check/check-sdoctest-bootstrap.shs`
- `scripts/check/check-seed-process-group-spawn.shs`
- `scripts/check/check-sffi-v2-authority.shs`
- `scripts/check/check-shs-path-conversion-equivalence.shs`
- `scripts/check/check-simpleos-ssp-linkage.shs`
- `scripts/check/check-slim-cli-link-map.shs`
- `scripts/check/check-split-impl-import-visibility.shs`
- `scripts/check/check-stage2-candidate-requalification.shs`
- `scripts/check/check-stage3-fdwalk-helper.shs`
- `scripts/check/check-stage3-hir-retained-parser-rss.shs`
- `scripts/check/check-stage3-resume-source-policy.shs`
- `scripts/check/check-stage4-continuation-receipts.shs`
- `scripts/check/check-stage4-dynamic-runtime-lane.shs`
- `scripts/check/check-stdlib-invoking-tree-wins.shs`
- `scripts/check/check-submodule-branch-ancestry-fixture.shs`
- `scripts/check/check-test-runner-cover-admission.shs`
- `scripts/check/check-test-runner-executes-bodies.shs`
- `scripts/check/check-torch-dyn-facade-lexical-owner.shs`
- `scripts/check/check-tracking-doc-registration.shs`
- `scripts/check/check-transient-scope-reclaims.shs`
- `scripts/check/check-tui-standalone-closure.shs`
- `scripts/check/check-use-target-resolves.shs`
- `scripts/check/check-webgpu-runtime-export-ownership.shs`
- `scripts/check/check-windows-async-stdio-transport.shs`
- `scripts/check/check-windows-checkout-damage-push.shs`
- `scripts/check/check-windows-coff-compat-alias-gc.shs`
- `scripts/check/gen-lib-unit-manifests.shs`
- `scripts/check/lib/simpleos-qemu-host.shs`
- `scripts/check/run-gate-tier.shs`
- `scripts/check/sign-local-ci-receipt.shs`
- `scripts/check/test-item5-app-runner-preflight.shs`
- `scripts/check/verify-local-ci-receipt.shs`
