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

## Attempt 4 scoped execution receipt

Frozen input `5bfe9a5ccd9177aeb90909bd21943f1f7fd62141`; Stage2 compiled
1,743 modules with zero failures and admitted binary SHA-256
`5113610940bf2fc94e281a7a19d63059b4997d86a552476ca5795861e82d4e20`.
The full CLI phase 1 loaded 7,378 logical rows with zero failures; the
previous source-ambiguity rejection was absent. A real worker entered HIR,
with 64 claims and 64 receipts. The next independent failure was unresolved
`SdnValue` in `src/lib/io_runtime.spl` (failed owner `lib.sdn.__init__`);
zero MIR claims, so the full CLI row failed. Evidence producer:
`stage2-compiler-tests/x86_64-unknown-linux-gnu/verification/logs/compiler_cli_build.log`
under the attempt-4 output root. Astra inspected the actual log and frozen
source. These observations qualify progress across the prior two blockers,
not the entire CLI, SDK, Stage3, or Stage4. The rebased landing delta must
preserve concurrent worker-launch admission changes; no claim of execution
against the rebased revision is made here.
