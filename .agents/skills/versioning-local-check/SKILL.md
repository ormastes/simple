---
name: versioning-local-check
description: Run local library version checks, Carbon pack build planning, mandatory repo audits, and optional out-of-repo host-signed CI check attestation before pushing a work/* branch or opening a PR.
---

# Versioning & Local Pre-Push Check Skill

Run this procedure before pushing any `work/*` branch or creating a PR.

## 1. Check Carbon Library Pack Versions (`nogc_*` / `gc_*` / `common` / `compiler_*`)

```sh
sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
```

- **PASS on body-only edit:** public interface hashes are unchanged; only edited libraries need rebuild (`REBUILD_LIB`) and binaries relink only (`RELINK_ONLY`).
- **FAIL (`VERSION_BUMP_REQUIRED`):** a public `pub fn`/`pub struct`/`pub enum`/`pub trait`/`pub class`/`export` surface changed in `src/lib/*` or `src/compiler/*` without bumping `semver` or `abi_major` in `config/build/carbon_lib_packs.sdn`. Bump the affected pack version (additive/compatible -> PATCH/MINOR; breaking ABI -> `abi_major` + MINOR/MAJOR) and re-run `--check-versions`.
- Inspect detailed impact anytime with:

```sh
sh scripts/build/build-carbon-libs.shs --plan --base origin/release/1.0.0
```

## 2. Run Mandatory Local Audits & Touched Tests

Run each check once cleanly on staged/committed changes:

```sh
sh scripts/audit/direct-env-runtime-guard.shs --staged
sh scripts/audit/compiler-sync-io-audit.shs --check
sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD
test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0
sh test/01_unit/scripts/build_carbon_libs_test.shs
sh test/01_unit/scripts/ci_host_attest_test.shs
```

If `.spl` files changed and a working `bin/simple` binary is available, run unit specs covering your modified modules.

## 3. Optional Host-Signed CI Check Attestation (Enrolled Hosts Only)

Only when running on a trusted physical/VM host enrolled in BASE `config/check/ci_trusted_hosts.sdn` with an outside-repo key & salt (`scripts/setup/setup-ci-host-key.shs`):

```sh
sh scripts/check/ci-host-attest.shs --checks audit-env,audit-sync-io,version-check --note --push-note
```

### Hard Security Rules (NEVER violate)
1. **Never fabricate test/check results or bypass execution.** `ci-host-attest.shs` is closed execution-only.
2. **Never read, copy, echo, or commit host private keys or `*.salt` files** into any repository file or PR output.
3. **Never add your own host key to `config/check/ci_trusted_hosts.sdn` in the same PR** whose checks you want skipped (`verify-ci-host-attest.shs` automatically rejects policy/trust/workflow PRs).

## 4. Push & Land PR

- Push only `work/<topic>`, open PR, inspect exact `gh pr diff`, post review summary comment, and merge (`--admin --merge`), then delete the remote `work/*` branch and temporary worktree.
