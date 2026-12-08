# Ordinary file-worker source proof rejects legitimate logical aliases

Status: source diagnosis, repair and installed verification pending.

Attempt 3 compiled all 1,743 Stage2 modules, passed sanity/receiver admission,
and reached the actual file-worker pool. The full CLI verification then
failed in phase 1 with `post-mir-source-ambiguous`, before any HIR/MIR
claim or module verdict. The exact frozen source was 5662ddc79fe3.
The retained full-CLI selection.v1 contains 4,324 unique physical identities.
The worker log records 4,430 pre-alias compiler rows plus 2,910 projected
aliases. The alias owner deliberately represents multiple logical module
spellings with the same physical path. The ordinary optional compact source
proof received the expanded logical owner vectors; its strict physical
identity check correctly rejected repeats.

Keep strict explicit post-MIR proof acquisition and revalidation unchanged.
For the ordinary file-worker optimization only, first validate logical alias
rows as distinct module spellings with identical physical content identity
and byte count, project the physical rows for comparison against the
authenticated selection, and decline compact authority when logical aliases
are present. That uses the existing full environment identity, never an
unverified compact key. Duplicated logical rows, conflicting bytes,
unselected/out-of-snapshot identities and malformed receipts remain errors.
No compiler producer fallback or skipped module verdict qualifies the fix.

The third build's admitted binary SHA-256 was
`9e77ac405ae77bb5f548e724aa78f676b41ec9b01bcbd55dfc02c835987e864f`.
The full CLI row exited 1 after 283 seconds; the test-runner build also
exited 1 after 78 seconds with the same error and zero claims. The overall
matrix was FAIL and the output was sealed against Stage3 resume. Its
admitted binary, runtime and logs remain preserved.

Astra traced the 4,430 pre-alias logical rows back to
`_driver_collect_frozen_compiler_source_v1`: even before indexed alias
discovery, the frozen source collector can emit multiple module names
over one selected file. The selected receipt itself has no duplicated
physical identity. Regression inputs now exercise both the actual alias
construction and the proof boundary's negative cases.
