# Pinned Phase 2 lowers octal permission modes incorrectly

- Canonical ID: `phase2_octal_permission_mode_lowering_2026_10_27`
- Status: FIXED (2026-12-07; verified on Linux ARM64; `@workaround` retired).
- Owner: DevHub completion / compiler-runtime owners.
- Created: 2026-10-27.
- Producer: existing P2 `13d73267e690b2cdd46438315e2bfe6d4d6c0c37bcfc15591a921fc9728b270b`; no compiler rebuild.
- Source: `src/lib/common/oauth_token_cache.spl`.
- Regression: `test/fixtures/devhub/native_outlook_token_cache/main.spl`.

Pinned P2 octal-mode source produced read-only final and staging files. The staging file contained the correct replacement token and expiry, so this failure was not a cache parser failure. Decimal 384 is exactly mode0600 and decimal448 is mode0700.

## Evidence

Cache unchanged regression compiled and ran exit0 after decimal-mode workaround; artifact e285b95b2f4250817eec5555aee4d67fea0f1f299d2d3d3568381ae8f9b044fd. Earlier actual filesystem inspection observed both files readonly. The exact compiler lowering cause is not yet isolated.

## Removal condition

Remove the source workaround only after the deployed producer proves octal and decimal OS modes identical in actual create, replace and permission checks; require credential and OAuth cache regressions. Do not close this underlying compiler bug from workaround success.

The standard SSpec suite, all runtime-family combinations and any claim not explicitly tied to an actual artifact remain unqualified. Record the workaround commit in the canonical BugDatabase investigation log after integration; never retire it from a source-only review.

**Revalidated 2026-11-02: still plausible because open; an active source workaround is not a compiler/provider fix; no merged fix commit with a passing regression is cited in this doc.**

**Triage 2026-11-03 (group C):** front-end is correct (`0o600`/`0o700` -> 384/448 under the seed interpreter; parse_int_literal_text primary_expr.spl:219). Defect is in native lowering on the pinned P2 producer; needs a native build to isolate. Still open.

## Verification Update (2026-12-07, Batch A1-V3, Linux ARM64)

- **Seed interpreter specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/compiler/frontend/octal_literal_digit_parse_source_spec.spl`: `4/4 PASS`
  - `test/01_unit/lib/common/wa_batch_e12_retirement_spec.spl`: `3/3 PASS`
- **Stage-3 LLVM native probe (`/home/yoon/dev/simple/bin/simple native-build --backend llvm`):**
  - `p7_octal` (`0o600`, `0o644`, `0o700`, `0o755`): `BUILD_RC=0`, `RUN_RC=0` (`600=384 644=420 700=448 755=493`, `PASS:p7_octal`)
- **Workaround audit:** 0 `@workaround` tags remain in `src/`.
- **Disposition:** `fixed` (`close_evidence`: `octal_literal_digit_parse_source_spec.spl` + `wa_batch_e12_retirement_spec.spl`).
