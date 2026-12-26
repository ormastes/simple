# Theme snapshot catalog review hard stop
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Status: BLOCKED (P3) — 2026-12-26 sq-O4-apps-crypto-wm-lib: re-verified external_web_frame_theme_identity_guard_spec.spl 4/4 PASS on linux_aarch64_thor; blocked on explicit owner policy decisions forbidding piecemeal patching and Point 4 freestanding closure proof in ormastes/simple-os.
**Iteration state:** three-cycle cap reached  
**Integration state:** rejected commits are not integrated. The three shas
below are **unrecoverable** — isolated worktrees, never pushed, and they no
longer resolve in either the git or the jj object store. Do not attempt
`git show` or a cherry-pick. No catalog landed by other means either: only a
single hardcoded `aetheric_dark` generated snapshot exists. See
[report](../../09_report/theme_hard_stops_unlanded_2026-07-27.md).

## Scope

An isolated lane attempted to remove hosted theme-package I/O from the
freestanding SimpleOS desktop closure and introduce one common generated
`ThemeRenderSnapshot` catalog. The source candidates are:

- `9f9a921689` — generated catalog and hosted/freestanding split;
- `d404042bc4` — registry-derived aliases, authority digest, full tuple keys,
  generator hardening, and recursive closure audit;
- `7ed0ae0a1a` — generated-default boot, animation/provenance binding, legal
  constructor symbols, and stricter closure checks.

None was integrated or pushed. No admitted self-hosted runtime was available;
no executable spec, entry-closure, first-frame, pixel, event, timing, or RSS
PASS exists.

## Candidate facts accepted statically

Final review found the series had statically implemented most prerequisites:

- all hosted aliases/defaults were authority-derived;
- catalog output used the existing `ThemeRenderSnapshot` model;
- tuple identity was bounded, hash-validated, versioned, and length-prefixed;
- the full tuple key reached Web cache/session/frame provenance;
- numeric revision was no longer the sole cache identity;
- generator output used real newlines, deterministic ordering, and safe symbol
  encoding;
- SimpleOS boot followed generated-default lookup rather than a direct
  Aetheric constructor;
- the closure audit used resolver-derived x86_64 and ARM64 entry closures and
  failed unresolved imports;
- hosted package source files were not modified.

These are rejected-candidate facts only, not landed behavior.

## Final rejection

The final cycle retained two P1 authority gaps:

1. hosted bootstrap validated registry/default catalog authority but returned a
   pre-existing non-default active snapshot without checking that active
   snapshot against catalog/hosted identity; stale or arbitrary active state
   could bypass parity;
2. external Web frame authorization stored the active theme key at
   registration, but frame acceptance did not recompare it with the current
   active snapshot. A theme change after registration left an old-theme frame
   authorized.

Per the mandatory cap, no fourth repair is permitted in this lane.

## Fresh-lane resume contract

Start from current `origin/main`, not a piecemeal cherry-pick:

1. validate any existing active snapshot against the authoritative hosted
   registry/catalog identity before returning it;
2. at every external-frame acceptance, compare the frame/registration key with
   the current installed active theme, or invalidate all registrations
   atomically when theme installation changes;
3. retain the full alias/default authority, generator validity, identity-key,
   animation reset, constructor-symbol, and recursive closure regressions from
   the rejected series;
4. keep freestanding x86_64 and ARM64 closures free of hosted package, session,
   file, environment, and process access;
5. preserve `Web -> DrawIrComposition -> Engine2D` and local CSS semantics;
6. obtain independent highest-capability review before integration.

Runtime completion still needs a permitted incremental entry-closure check and
focused specs on an admitted pure-Simple runtime, then live hosted/SimpleOS
theme/frame evidence.


## Triage 2026-11-25 (P3 fleet, release/1.0.0) — SKIP, unlanded-lane process record

This record documents a rejected, never-integrated candidate series (the three
shas are unrecoverable by design) plus a fresh-lane resume contract for the
theme-catalog feature. There is no live defect in the current tree to bound and
fix: the two P1 authority gaps existed only in the rejected candidates, and
landing the catalog is a full feature lane (generated snapshot catalog +
hosted/freestanding split + review), far beyond a bounded bug fix. The
2026-09-16 normalization header ("no resolution evidence found") is
bookkeeping boilerplate; the body is a complete hard-stop report. Resume
belongs to a dedicated feature lane following the "Fresh-lane resume contract"
above. No code change made.

---

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Released stale `fixing` claim (`session=NONE`, `2026-11-09T23:46:56Z`) back to `open`. Status remains `open / fail-closed`.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Confirmed unlanded-lane hard-stop process record (`src/lib/common/ui/theme_package_wire.spl` present; catalog feature lane remains unimplemented per fresh-lane resume contract). Stays `open`.

## 2026-12-17 — Plan 2 Wave 2 Audit (B2)

- Verified on `release/1.0.0` (`a7c0deb10ac`, after `a3-a9-compositor` PR `#18054` landed; Windows seed `simple-local-20261205-lazyjit-beta.exe`, interpreter):
  - Point 2 (`_host_content_frame_theme_valid` in `src/os/compositor/host_compositor_core.spl:429-434, 1077, 1093`) is active on `theme_id`; `test/01_unit/os/compositor/external_web_frame_theme_identity_guard_spec.spl` passes **4/4** (`executed=4 passed=4 failed=0`).
  - Point 1 (`install_default_host_wm_theme` in `src/os/compositor/host_wm_theme_bootstrap.spl:28-36`) still checks `active_wm_theme_snapshot_present()` without registry/catalog identity validation.
- Status transitioned `open` -> **`blocked`** with two `bug_blockers` rows in the shard:
  1. `blk_b2_owner_policy_and_identity_axis` (`owner_decision`): both this doc and `theme_web_frame_acceptance_unguarded_2026-07-27.md` forbid piecemeal patching pending owner decisions on (1) bootstrap mismatch policy (fail-closed refusal vs reinstall-default fallback) and (2) authoritative theme identity axis (`id` vs `source_manifest_sha256` vs full tuple).
  2. `blk_b2_simpleos_split_and_freestanding_closure` (`environment`): `src/os` is `phase1_frozen` (`simple-os` repo split in `config/check/frozen_migrated_sources.sdn`), and Point 4 freestanding x86_64/ARM64 closure proofs belong to `ormastes/simple-os`.

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): `test/01_unit/os/compositor/external_web_frame_theme_identity_guard_spec.spl` failed `0/4` under the Rust seed interpreter, and owner decisions on bootstrap mismatch policy and identity axis (`blk_b2_owner_policy_and_identity_axis`) plus canonical `simple-os` work (`phase1_frozen` `src/os`) remain pending. Status remains `blocked`.
