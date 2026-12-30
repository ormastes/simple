# Dangling-Reference Owner Map + Check-Trio Refresh — TODO #1444 (2026-12-22, lane fc-e)

- **Row:** `todo:1444` (P3, testing) — "Resolve the 30 findings by owner in
  `doc/10_metrics/tracking/dangling_reference_census.md` … Verify the orphan
  and registration checks before closure."
- **Linked bug:** `verification_layer_orphans_and_dangling_refs_2026-08-02`
  (`scripts/check/check-dangling-references.shs`).
- **Base:** `origin/release/1.0.0` @ `fac1cdbbf3a` (worktree
  `.claude/worktrees/fc-e`, Windows Git Bash host).
- **Scope:** host-side owner map + fresh check-trio evidence. **No source,
  spec, baseline, or workflow file was modified.** All executable halves
  remain NEEDS-RUNTIME (`.spl` specs cannot run on this host: the Rust seed
  cannot parse the current stdlib).

## 1. Fresh check-trio evidence (all run this lane, 2026-12-22)

| Check | Result | Previous |
|---|---|---|
| `check-dangling-references.shs` (full corpus) | **PASS — 21712 files, 0 dangling references** | 2026-12-18: 21596 files / 0 dangling (linux_aarch64_gb10); 2026-12-20 lane ran scoped scans only |
| `check-extern-registration.shs` | **PASS — 16496 declaration sites, 1794 non-bare unregistered (existing debt)** | 2026-12-20: 16524 sites / 1817 unregistered — debt draining (1817 → 1794) |
| `check-guard-wiring.shs` | **FAIL — 2274 guards, 17 NEW unwired (551 baselined), 0 stale/opt-out violations** | 2026-12-20: 4 NEW unwired — **regression +13** |

The 17 new unwired guards (none referenced from `.github/`, `scripts/hooks/`,
`scripts/ci/`, or `config/ci/` at HEAD — verified by tree grep):
`check-freebsd-pkg-staging.shs`, `check-release-pr-runner-isolation.shs`,
`check-simpleos-arm64-el0-fsync.shs`, `check-simpleos-arm64-el1-permissions.shs`,
`check-simpleos-arm64-fat32-preopen.shs`, `check-simpleos-arm64-fat32-reject.shs`,
`check-simpleos-arm64-fd-flags.shs`, `check-simpleos-arm64-gpu-scanout.shs`,
`check-simpleos-arm64-load-segments.shs`, `check-simpleos-arm64-mmap-exhaustion.shs`,
`check-simpleos-arm64-ram-fd.shs`, `check-spipe-artifact-ledger.shs`,
`check-watchdog-proc-stat-detached-zombie.shs`, `merge-group-trusted-tier-test.shs`,
`replay-dynload-exact-lifecycle.shs`, `rv32-nvme-fw-in-loop-receipt-test.shs`,
`test-windows-p4-link-capture.shs`.

Per the checker's own contract these must be wired into CI/hooks or carry a
reasoned `scripts/check/guard_wiring_optout.txt` entry — that is a deliberate
owner/CI decision, **not done in this lane**.

## 2. Owner map — the 30 census findings (disposition at HEAD)

The "30 findings" are the residual set from the census doc
`doc/10_metrics/tracking/dangling_reference_census.md` (2026-12-15
counter-example section): 9 legacy-UI-example + 14 native-object-cache +
7 parser-SIMD-capability references.

| # | Finding group | Owner | Disposition | Evidence |
|---|---|---|---|---|
| 1-7 | 7 parser SIMD capability refs (`parser_structural_{guarded_call,guarded_scope,package_owner}.spl`) | compiler loader/frontend | **RESOLVED-MOVED** | `src/compiler/80.driver/parser_simd_execution_capability_v1.spl` + `src/compiler/70.backend/backend/native/parser_byte_avx2_lowering.spl` landed 2026-12-18; scoped scans 0 dangling; receipts 2/2, 6/6, 5/5, 4/4 |
| 8-14 | 14 native object cache refs (`native_object_publication_decision_v1.spl`) | compiler cache (80.driver) | **RESOLVED-MOVED** | `src/compiler/80.driver/cache/native_object_identity_codec_v1.spl` (NOS1/NOA1/NOR1, domain-separated SHA-256, golden digests); scoped scans 0 dangling; receipts 6/6, 3/3, 2/2 |
| 15-23 | 9 legacy-UI-example refs | std examples (compiler_rust/lib/std) | **RESOLVED** | 2026-12-16 migration onto `common.ui.*`/`nogc_*`/`gc_*` providers; scoped scan `43 files, 0 dangling`; 3/3 spec on Stage-4 rc.71 Windows interpreter |
| 24 | pkg inspect full-file reader (`read_spk_file`) | OS package CLI (`src/os/tools/pkg`) | **RESOLVED (host-side)** | Reader exists, reads to EOF, loud over-limit error, no silent truncation; `spk-crypto-policy-guard.shs` PASS this lane |
| 25-26 | legacy socket + HTTP request integration | legacy runtime | **NEEDS-RUNTIME** | live TCP/UDP + request paths need the legacy runtime; no network sent by policy |
| 27 | full-width P-521 inversion | OS crypto (`src/os/crypto/ecdsa_p521.spl`) | **NEEDS-RUNTIME** | `mod_inv_ct` in `src/lib/common/math/bignum/fixed.spl`; 3/3 small-modulus spec; full-size vectors + timing unproven |
| 28 | native AVX2 execution + affinity pinning | parser SIMD capability | **NEEDS-RUNTIME** | lease fails closed by design without native hooks; `rt_parser_mask_call_u8x32` unexercised |
| 29 | extern registration debt | per declaration owner | **DRAINING, not closed** | 1794 non-bare unregistered at HEAD (was 1817 on 2026-12-20); check PASS |
| 30 | guard orphans | infra/CI | **REGRESSED** | 551 baselined (unchanged) **+ 17 NEW unwired** — see §1 |

Full-corpus confirmation this lane: **0 dangling references across 21712
files at HEAD** — the "repair unresolved callers or declarations" half of the
row is host-verified complete as of 2026-12-22.

## 3. Verdict for row 1444

- Host-doable analysis + verification: **DONE** (this doc; full dangling scan
  0/21712; extern-registration PASS; guard-wiring re-measured).
- Keeps the row **OPEN** on two host-visible items: (a) the 17 NEW unwired
  guards need a wiring/opt-out decision by their authors or CI owner;
  (b) extern-registration debt (1794) keeps draining but is not 0.
- NEEDS-RUNTIME (unchanged from 2026-12-20 dispositions): legacy socket/HTTP
  integration, full-width P-521 inversion, native AVX2 + affinity execution,
  guest pkg descriptor-call/CLI verification on deployed SimpleOS, and all
  Windows-native/Linux/macOS example runs.
- Gate note: `check-guard-wiring.shs` currently FAILs on
  `origin/release/1.0.0` HEAD independent of this row — flagging for the CI
  owner; this lane deliberately did not add opt-out lines "merely to make
  this pass".

## 4. Evidence commands (all run at `fac1cdbbf3a`)

```sh
sh scripts/check/check-dangling-references.shs
# -> check-dangling-references: PASS -- 21712 file(s) checked, 0 dangling references

sh scripts/check/check-extern-registration.shs
# -> OK: scanned 16496 declaration sites (1794 non-bare sites unregistered)

sh scripts/check/check-guard-wiring.shs
# -> FAIL — 2274 guard(s) checked, 17 NEW unwired (551 baselined), 0 stale

# none of the 17 is referenced from wiring surfaces:
grep -rn "check-freebsd-pkg-staging\|check-spipe-artifact-ledger\|merge-group-trusted-tier-test" \
  .github/ scripts/hooks/ scripts/ci/ config/ci/ | grep -v guard_wiring
# -> no matches
```
