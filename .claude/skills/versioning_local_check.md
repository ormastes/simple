---
name: versioning_local_check
description: Run local library version checks, Carbon pack build planning, mandatory repo audits, and optional out-of-repo host-signed CI check attestation before pushing a work/* branch or opening a PR.
---

# Versioning & Local Pre-Push Check Skill

Run this procedure before pushing any `work/*` branch or creating a PR.

## 1. Check Carbon Library Pack Versions (`nogc_*` / `gc_*` / `common` / `compiler_*`)

```sh
sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
```

- **PASS on body-only edit:** public interface hashes are unchanged; only edited libraries need rebuild (`REBUILD_LIB`) and binaries relink only (`RELINK_ONLY`).
- **FAIL (`VERSION_BUMP_REQUIRED`):** a public surface changed without bumping `semver` or `abi_major` in `config/build/carbon_lib_packs.sdn`. Bump the affected pack version and re-run `--check-versions`.

## 2. Run Mandatory Local Audits & Touched Tests

```sh
sh scripts/audit/direct-env-runtime-guard.shs --staged
sh scripts/audit/compiler-sync-io-audit.shs --check
sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD
test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0
sh test/01_unit/scripts/build_carbon_libs_test.shs
sh test/01_unit/scripts/ci_host_attest_test.shs
```

## 3. Optional Host-Signed CI Check Attestation (Enrolled Hosts Only)

Only on a host enrolled in BASE `config/check/ci_trusted_hosts.sdn` with outside-repo key + salt:

```sh
sh scripts/check/ci-host-attest.shs --checks audit-env,audit-sync-io,version-check --note --push-note
```

Never fabricate verdicts, expose private keys/salts, or self-enroll a key in the same PR.
