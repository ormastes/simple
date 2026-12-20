# System Test Plan: Complete Executable and Self-Installing SPK

Date: 2026-12-07 · Branch: `release/1.0.0` · Spec:
`test/03_system/app/pkg/feature/spk_executable_and_self_installer_spec.spl` · Manual:
`doc/06_spec/03_system/app/pkg/feature/spk_executable_and_self_installer_spec.md`

## Acceptance Matrix (10 Proposal Scenarios)

| # | Scenario | Coverage & Assertions |
|---|---|---|
| 1 | Direct app launch from spaces/Unicode path outside Git without Simple | Native `spk-executable/1` launched with `env -i` from `chmod 0555` directory; verifies compressed resource content, `argv`, non-zero exit status, and zero install receipt written. |
| 2 | Trusted SDK setup on fresh offline machine | Native `spk-installer/1 --unattended --prefix <dir>` installs offline closure; installed CLI reports identity, runs sample, and `pkg verify` passes managed receipt. |
| 3 | Same archive from registry, local media, and embedded setup | Compares host/phase/profile selection, payload bytes, member SHA-256/SHA-512 digests, and active dependency graph across `pkg install --archive`, offline snapshot, and installer bundle. |
| 4 | Native library and SIMD variants | Highest admitted compatible tier wins; scalar baseline works without optional instructions; foreign targets and equal-rank ambiguous matches fail closed. |
| 5 | Bad trailer, intersecting ranges, invalid RLE/paths, excessive expansion | Exercises zero-length, boundary-sized, overlapping, traversal-path, corrupted-RLE, and bomb-expansion inputs before execution or allocation. |
| 6 | Replaced artifact + matching adjacent checksum / substituted inner bundle or role | Trusted v2 verifier rejects tampered archive even when adjacent checksum matches, and rejects role/inner-bundle substitution leaving zero active generation. |
| 7 | Truncated ML-DSA-87 sig, missing dual sig, revoked signer, stale snapshot, downgraded schema | All install sources reject with exact typed policy failure reason. |
| 8 | Interrupted stage, repeat no-op, missing archive on repeat | Incomplete stage never corrupts active generation; retry converges; warm no-op succeeds without archive available under valid policy. |
| 9 | Signed final binary trailer discovery & relocation | Trailer appended with trailing signature block is discovered via bounded tail scan; resource access and variant validation pass after relocation. |
| 10 | Legacy archive/SPK1 replay, v2 upgrade, rollback, and uninstall | Historical v1 fixture replays cleanly; v2 upgrade enforces floor; policy-permitted rollback restores prior generation; uninstall removes owned entrypoints while preserving shared deps. |
