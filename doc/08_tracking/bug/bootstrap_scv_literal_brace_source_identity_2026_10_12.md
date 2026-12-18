# Bootstrap SCV rejects literal tracked brace filenames

**Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

GitHub: https://github.com/ormastes/simple/issues/3340 — OPEN.

Canonical BootstrapProductScv::source_path rejects literal braces in valid tracked source filenames, aborting the mandatory generator SCV post-verification.

Actual retained generator diagnosis: `normal-generator-launcher-e644/owned/generator-e6447d0d10f2-6e979e69cbff-attempt02/bounded-source-diagnosis.json` reports the canonical tool-root validator lines85–88 rejects authenticated auxiliary source-inventory rows33785 and39572:

- test/03_system/stress/stress_{2..25}_system_spec.spl
- test/system/stress_{2..25}_system_spec.spl

Both are literal Git-tracked names; no brace expansion is intended. Frozen payload inventory had0 unsafe members. Current local4a806aaddc250177c21da54b0f38959dd2b86906 and fetched remote retain the brace-excluding alphabet. Do not delete/skip these files or waive SCV verification.

Narrow proposal adds literal escaped `{`/`}` bytes to the existing src/test alphabet and retains exact traversal/empty-component/NUL/backslash/colon/framing restrictions, digest checks and symlink/unbound auxiliary rejection. Same expanded host fixture fails old validator with unsafe SCV source identity; proposed external validator passes24 authenticated auxiliary checks once, including exact brace paths, traversal/NUL, linked source/auxiliary directory and unknown members.

Status OPEN: external source/host-control proof only. No new native allocation, compiler build, actual generator retry, runtime/callback/link/Phase3 success, source-tree edits or gate waiver. A newly sealed canonical tool bundle and actual post-verification must still qualify the retained generator product. Old scope/runtime qualification remains HOLD.

## Status 2026-11-03: fix-implemented-verification-pending

Braces are in the `source_path` alphabet (scripts/bootstrap/lib/BootstrapProductScv.pm:88). Repro:
`sh scripts/bootstrap/tests/product-scv-auxiliary-test.shs` on Linux (Windows run trips on the
embedded-newline argv case before the brace checks matter); then the actual generator SCV post-verification.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `product-scv-auxiliary-test.shs` (28/28 PASS); `scv_directory_alias_snapshot.spl` hits `rc.71` `rt_mutex_new` panic. Remains `verification_pending` awaiting generator SCV post-verification.

## 2026-12-18 Lane B Re-verification (`7778627fef16`)

- `sh scripts/bootstrap/tests/product-scv-auxiliary-test.shs`: `PASS: 28 authenticated SCV auxiliary acceptance/rejection checks` (`exit 0`).
- Remains `verification_pending` per `blk_w1_scv_stage3_bundle`.
