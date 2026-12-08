# SPM Beta / RC Prerelease Search & Download Policy

*Source specification: [`spm_prerelease_beta_rc_policy_acceptance_spec.spl`](../../../../test/03_system/app/spm/feature/spm_prerelease_beta_rc_policy_acceptance_spec.spl)*
*Requirements covered: `REQ-PRE-001`, `REQ-PRE-002`, `REQ-PRE-003`, `REQ-PRE-004`, `REQ-PRE-005`*

---

## Purpose & Operator Workflow

By default, `spm` and `pkg` disable both **searching** and **downloading** beta/RC/alpha prerelease packages and tool builds (`Disallow`). Stable releases (`1.0.0`, `1.2.3+20261208`, `tools-v1.0.0`) remain searchable and downloadable without extra configuration.

Operators can opt in either per invocation or persistently via canonical SDN:

```powershell
# Per-command opt-in
spm search caret_suite --rc
spm install caret_suite --rc
pkg tools list --beta
pkg install @ormastes/demo@1.0.0-rc.1 --prerelease

# Persistent SDN policy (`~/.config/simple/spm_prerelease_policy.sdn`)
spm config prerelease status
spm config prerelease set allow --org=ormastes --pkg=caret_suite
spm config prerelease menu --script=disallow-org-locked:ormastes
spm config prerelease reset
```

## Scenarios Covered

1. **Default Off & SemVer Channel Classification (`REQ-PRE-001`):** Pure policy resolves `search_mode = disallow` and `download_mode = disallow` when no config/env/CLI override exists; `-rc`, `-beta`, `-alpha`, and `rc-*` tags classify as `BetaRc` while `+build` metadata alone remains `Stable`.
2. **Search Gating (`REQ-PRE-002`):** Offline registry search and GitHub tool release listing omit beta/rc versions unless `--beta` / `--rc` / `--prerelease` or persistent SDN `allow` is active.
3. **Download & Resolver Gating (`REQ-PRE-003`):** Auto-selection chooses older stable `tools-v1.0.0` over newer `tools-2.0.0-rc.1`, and `download_and_install_github_tools`, `registry_install_cli`, and `resolve_dependencies_checked` refuse beta/rc versions by default until explicitly enabled.
4. **Org/Package SDN Policy, Locked Org Clamp & Untrusted Manifest Guard (`REQ-PRE-004`):** `spm config prerelease` persists org/package rules cleanly, locked org disallows clamp package opt-ins back to `Disallow`, and untrusted `package.sdn` manifests cannot escalate past user/org policy.
5. **Fail-Closed Validation (`REQ-PRE-005`):** Rejects unknown `--channel=*` flags, missing SDN schemas, unknown keys, and path-traversal org/package identifiers.
