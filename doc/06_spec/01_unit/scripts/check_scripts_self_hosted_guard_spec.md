# Hardened Self-Hosted Guard for Check Scripts (`TODO 324`)

**Source Spec:** [check_scripts_self_hosted_guard_spec.spl](../../../../../../test/01_unit/scripts/check_scripts_self_hosted_guard_spec.spl)
**Covers:** `scripts/check/check-aot-smoke.shs`, `scripts/check/check-app-root-dynload-startup.shs`, `scripts/check/check-binary-sspec-evidence.shs`
**Tracks:** `TODO 324`

## Overview

Verifies that `check-aot-smoke.shs`, `check-app-root-dynload-startup.shs`, and `check-binary-sspec-evidence.shs` wire `scripts/check/lib/require-self-hosted.shs` and exit `2` (`ERROR — nothing was checked`) when invoked against a Rust bootstrap seed while preserving `--selftest-only`.

## Scenarios

1. **Seed Rejection Across Hardened Scripts:** Feeds a stub binary emitting the Rust bootstrap seed warning and asserts all 3 scripts exit `2`.
2. **Selftest Preservation:** Confirms `check-binary-sspec-evidence.shs --selftest-only` exits `0` with `PASS`.
