# Pre-existing test-tree divergence, and the mirror the ed25519 fix missed
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** OPEN (backlog pre-existing); the newly-introduced pair is FIXED here.

## The regression this fixes

The ed25519 secret-scalar-branch fix updated
`test/01_unit/lib/crypto/ed25519_ct_property_spec.spl` but left its live
duplicate `test/unit/lib/crypto/ed25519_ct_property_spec.spl` untouched.
That pair was byte-identical before the fix landed, so the change newly
diverged it. Detected by:

```
check-test-tree-divergence-delta: FAIL — 1 newly introduced:
  unit:lib/crypto/ed25519_ct_property_spec.spl
```

Mirrored rather than baselined: the divergence was introduced by that change,
so the scoped-delta escape hatch explicitly does not cover it.

## The pre-existing backlog (recorded, not adopted)

`.claude/rules/vcs.md` requires that landing on a divergence delta-PASS record
the pre-existing offender list. Guard 7 in `--ref` mode is RED identically at
the base and at the fixed tip:

```
check-test-tree-divergence: FAIL — 829 diverged vs 813 baselined
  (17 new, 1 fixed-but-still-baselined); 3 mirror-only
  (1 unallowlisted, 0 stale-allowlist)
check-test-tree-divergence-delta: PASS — 19 pre-existing offender(s),
  0 introduced by this range
```

The full 829-entry list captured at the base is stored alongside this file as
`test_tree_divergence_preexisting_2026-08-17.txt`. This backlog is owned by
whichever lane last touched the duplicate trees; nothing here widens it.


## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the recorded status: OPEN (backlog pre-existing); the newly-introduced pair was FIXED in the original triage. The surviving divergence items are pre-existing backlog owned by their lanes. No in-lane change.

## Update 2026-11-29

- **Lane:** 2A (`tracking-clobbers`), audited on `release/1.0.0` (`3a5451c3463`).
- **Duplicate tree retirement:** Legacy `test/unit/` and `test/integration/` no longer exist (consolidated into `test/01_unit/` and `test/02_integration/` across PRs #7927, #7928, #7930, #7931, #7932, #7934). `scripts/check/check-test-tree-divergence.shs`, `check-test-tree-divergence-delta.shs`, and baseline files were retired in `abb2fe62cc6` / PR #7935 (`cf05511bb47`, 2026-11-09).
- **Live verification:** `test/01_unit/lib/crypto/ed25519_ct_property_spec.spl` is the sole copy in `test/` and passes (`SIMPLE_LIB=src bin/simple test test/01_unit/lib/crypto/ed25519_ct_property_spec.spl --mode=interpreter`: `outcome=OK`, `8 passed, 0 failed`).
- **Status:** `closed-obsolete`.
