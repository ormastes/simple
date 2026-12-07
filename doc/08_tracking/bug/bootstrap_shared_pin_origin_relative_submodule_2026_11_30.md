# Shared source pin loses its host origin

Central ID: `bootstrap_shared_pin_origin_relative_submodule_2026_11_30`.

Status: FIXED (verified 2026-12-07 on `origin/release/1.0.0` via `test_bootstrap_pin_origin.py`, `bootstrap-pin-archive.shs --selftest`, and SSpec reproducer/prevention specs).

Run46307008709, Windows MSVC job141484554043, source1294dcbb76f3f6e79736e81206c2f6ac731e78a6 failed before stage2 on2026-11-29T21:02Z. Rust seed/native runtime construction and source/storage projection completed. Canonical bootstrap then refused `transport 'file' not allowed` while initializing the exact recorded `.spipe/spipe` gitlink. No P2/P3 or packaged Hello was admitted.

`bootstrap-pin-archive.shs` makes a shared clone from the host checkout. Git consequently sets that local checkout as the pin's origin. The committed `.gitmodules` entry is `../Spipe.git`; canonical `bootstrap-windows.sh` therefore resolved it to the actual logged `D:/a/simple/Spipe.git`, instead of the host's HTTPS sibling repository. File transport refusal was correct; enabling it would hide the broken origin authority.

A real no-network Git fixture reproduced this with the canonical pin owner: public fixture HTTPS host origin became a local pin origin, and `git submodule init` resolved the relative URL locally. Changing only fixture origin metadata back to the host origin and synchronizing produced the expected HTTPS sibling URL. No submodule fetch, compiler, native program or old selftest was executed. Original proof and terminal logs remain outside worktrees under `C:/dev/phase4-checker-evidence/msvc-pin-origin-20261130` and `C:/dev/lanes/phase4-msvc-producer-evidence-20261130/repaired-1294`.

The repair captures the configured host origin once and preserves its spelling on a fresh shared pin before publication. Originless local repositories retain their existing behavior. Reused pins with a configured host-origin mismatch fail closed without rewriting historical pin/source/cache data. URL authorities containing HTTP-style userinfo or SSH passwords fail generically before copying, without printing the captured URL. No global Git configuration, protocol allowance or recorded gitlink changes are made.

Focused regression: `python -m unittest discover -s scripts/check/tests -p test_bootstrap_pin_origin.py -v`. It executes actual Git and the canonical shell owner, checking relative HTTPS resolution, exact HEAD/gitlink/alternates, valid reuse, mismatched-origin refusal, standard SSH spelling, an originless control and credential refusal without echo. PASS once: one fixture in200.068seconds, recorded in the external `regression.log`; owner shell syntax and fixture AST checks also passed. The workflow runs it before expensive compiler setup with a five-minute bound. Native changed-recipe MSVC qualification remains pending review/dispatch.

Operational evidence: the canonical registration/scoped-reap/claim wrapper held its global lease from21:06:59Z until21:12:48Z (349seconds); the claim row was persisted at21:10:16Z. Commands completed once without retry, manual unlink or a second global reap. No CPU/wait cause is inferred from that elapsed-time observation.

## 2026-12-07 Verification Addendum (`goal-a3-a1-5`)

- Re-verified `scripts/bootstrap/bootstrap-pin-archive.shs` host-origin preservation and fail-closed guards:
  - `python3 -m unittest discover -s scripts/check/tests -p test_bootstrap_pin_origin.py -v` -> `Ran 1 test in 0.367s` (`OK`).
  - `sh scripts/bootstrap/bootstrap-pin-archive.shs --selftest` -> `PASS — 11 selftest assertion(s) checked`.
  - Added SSpec reproducer [shared_pin_origin_repro_spec.spl](file:///home/yoon/dev/simple-wt-goal-bugs-3/test/01_unit/bootstrap/shared_pin_origin_repro_spec.spl) and prevention [shared_pin_origin_prevention_spec.spl](file:///home/yoon/dev/simple-wt-goal-bugs-3/test/01_unit/bootstrap/shared_pin_origin_prevention_spec.spl).
