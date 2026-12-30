# Global SFFI ratchets drift and expose unhardened families
## Open 2026-11-11 — LIVE, both guards still fail (lane ne10; see addendum)

- **Status:** OPEN (reopened 2026-12-23, vpclean-l1). The raw SFFI ratchet reports 4922 new and 4866 stale rows. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.
- **Previous status:** wait-verify (2026-12-08 A3-V1: `optional_tuple_byte_array_slot_spec.spl` 1/1 PASS and checked `bench_udp_echo.spl` copies verified on `thor`; owner-lane ratchet baseline regen and remaining crypto/TCP/steam/dlopen hardening pending; previously re-confirmed LIVE 2026-11-11 lane ne10)
- **Filed:** 2026-08-26
- **Area:** SFFI admission and unsafe-surface tooling
- **Severity:** critical — global safety gates are not green

## Evidence

`scripts/check/check-raw-sffi-unsafe-ratchet.shs` reports 11,356 `rt_`
declarations: 2,826 tagged, 8,281 untouched, and 0 signed-admitted. Its baseline
comparison fails with 540 new and 3,435 stale entries. Regenerating the baseline
would silently grandfather new unsafe declarations and is not an acceptable
fix.

`scripts/audit/sffi-null-signature-guard.shs` independently fails. Checked
dynload/symbol providers and typed boolean thunks have since removed those WFFI
findings, but stale TCP/UDP ABI expectations, runtime null contracts, and missing
checked crypto bindings remain.

## Unblock condition

Review the 540 new declarations by provider family: remove duplicates, add
minimal lexical unsafe contracts where raw access is required, or replace
fabricated-value APIs with checked status/out contracts. Remove only genuinely
stale baseline rows. Implement signed exact-artifact admission, then require
both commands to pass without broad exclusions or baseline regeneration.

---

## 2026-11-11 addendum — lane ne10 (P3 traverse, batch ne10)

**Verdict: LIVE — keep OPEN.** Both guard commands were re-run on this tree; both still fail, in
the same families named above.

- **`scripts/check/check-raw-sffi-unsafe-ratchet.shs` → exit 2.** The contract inventory itself
  fails before baseline comparison:
  `SFFI contract inventory: FAIL source_variants=402/399 migration=3876/3546` — both over their
  ratchet ceilings. Measured now: total=14,854 declarations (was 11,356 at filing),
  unsafe_tagged=4,305, **signed_admitted=0** (unchanged), untouched=8,640. Debt grew past the
  tightened thresholds; the drift direction is still adverse.
- **`scripts/audit/sffi-null-signature-guard.shs` → exit 1.** Failing findings include the exact
  families this record names: stale TCP/UDP ABI expectations (`rt_io_udp_recv_from` raw `[u8]`
  declarations/calls in `src/lib`, `test/05_perf/bench/http_server/bench_udp_echo.spl`,
  `test/01_unit/compiler/mir/optional_tuple_byte_array_slot_spec.spl`) and missing checked
  crypto bindings (`ecdsa_p256_sign_fixed` in `src/os/crypto/ecdsa_p256.spl`,
  `cose_sign1_create` in `src/os/crypto/cose.spl`, plus sshd/jwt call-site lints).
- **Unblock condition status:** not met. Signed exact-artifact admission is still absent
  (signed_admitted=0 everywhere), and neither command passes without exclusions or a baseline
  regeneration. The required provider-family review/hardening work is a large audit lane, out of
  scope for P3 traverse.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne10 re-ran both guards: raw-sffi ratchet exit 2 (inventory over ceilings; signed_admitted=0 unchanged) and null-signature guard exit 1 in the named families. Unblock needs signed exact-artifact admission + provider-family hardening — a large audit lane.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** Prior-lane 2026-11-11 re-run stands: raw-sffi-unsafe-ratchet exits 2 (inventory itself over ratchet ceilings, signed_admitted=0) and sffi-null-signature-guard exits 1 (stale TCP/UDP ABI expectations + missing checked crypto bindings). The provider-family review/hardening and signed exact-artifact admission are a large audit lane, out of scope for P3 traverse.

## Update 2026-11-29 (Lane 2C vp-linux-scripts)

Re-verified on Linux aarch64:
- `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/mir/optional_tuple_byte_array_slot_spec.spl --mode=interpreter --clean --fail-fast`: `1 total, 1 passed, 0 failed` (exit 0).
- `sh scripts/check/check-raw-sffi-unsafe-ratchet.shs`: exit 2 (`SFFI contract inventory: FAIL source_variants=412/399 migration=4035/3546`, `total=14731 unsafe_tagged=4654 signed_admitted=0 untouched=8279`, `ERROR — raw SFFI inventory failed; nothing was checked`).
- `sh scripts/audit/sffi-null-signature-guard.shs`: exit 1 (remaining findings across TCP/steam/dlopen/crypto families; UDP `bench_udp_echo.spl` findings previously cleared).
- Status remains `fix-implemented-verification-pending` (baseline regeneration and crypto signature changes deferred to SFFI authority lane per bug doc).

## 2026-12-18 Verification Addendum (`carb2-L3`, thor linux-aarch64, `03f158655a4`)

- **Verdict: `verification_pending` (NOT closed)** — global SFFI ratchets remain failing and `signed_admitted=0`.
- `SEED` (`7822808a`) `test/01_unit/compiler/mir/optional_tuple_byte_array_slot_spec.spl`: `1 total, 1 passed, 0 failed`.
- `test/perf/bench/http_server/bench_udp_echo.spl` and `test/05_perf/bench/http_server/bench_udp_echo.spl`: confirmed byte-identical (`cmp -s`) using checked `([u8], text)?` UDP ABI.
- `sh scripts/check/check-raw-sffi-unsafe-ratchet.shs`: `exit 1` (`total=16332 unsafe_tagged=5813 signed_admitted=0 untouched=8818`; `FAIL — untagged raw SFFI baseline drift: current=10462 new=4886 stale=4858`).
- `sh scripts/audit/sffi-null-signature-guard.shs`: `exit 1` (`rg: not found` on host `thor`; direct source grep confirms `src/os/crypto/ecdsa_p256.spl` `ecdsa_p256_sign_fixed`/`ecdsa_p256_verify_fixed` still return `[u8]`/`bool` and `src/os/apps/sshd/ssh_kex_crypto.spl:406` + `src/lib/common/jwt/sign.spl:381` call without `?`).

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `sh scripts/check/check-raw-sffi-unsafe-ratchet.shs`: `FAIL` (`rc=1`, `total=16343 unsafe_tagged=5813 signed_admitted=0 untouched=8829`; `FAIL — untagged raw SFFI baseline drift: current=10473 new=4897 stale=4858`).
- `sh scripts/audit/sffi-null-signature-guard.shs`: `FAIL` (`rc=1`, remaining TCP/steam/dlopen/crypto SFFI lint findings).
- **Reason kept `verification_pending`:** Blocker `blk_sffi_ratchets_red` remains open across both global SFFI gates (`signed_admitted=0`).
