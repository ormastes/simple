# Release maintenance — urgent verification and test-file identity routing

Pinned release c423b3c7aa21e23c8d9cf94a6a4885325461dcb5. Urgent worklist: 394 distinct valid nonterminal P0/P1 identities (235 bugs, 159 TODOs), with exact tracker line, owner route and verification prerequisite. 108 focused spec routes; 63 shell guard references. Existing 64 defensive-owner-only records are not instructions to reproduce security-sensitive defects.

Test debt inventory: 1,345 distinct historical identities; 484 failed, 830 unknown, 31 passed. 1,218 normal failed/unknown exact files present and waiting for admitted runtime; 4 defensive-owner review; 92 missing path records. Of 71 single-basename candidates, 43 conflict with existing target test identities, 26 lack adequate content identity and one needs defensive owner review. No automatic reassignment or merge.

One exact move is admitted: test/file/suite ID 659, old mono/mold_pure_spec.spl to linker/mold_pure_spec.spl. Git history commit 42cf9e4e491be012c81b0539ff49301eddfcc76f is an ancestor of the pinned release; old parent blob and current target blob both 19090853a66bd2307f53932df719d8cef8e317d2. No conflicting target test ID exists. String ID 659 references only file path and test name for that same row, so one string value changes both keys without changing IDs, suite, status, validity, resource evidence or other rows. Original path is retained in history worklist. Historic unknown remains unknown; 91 missing records remain and normal present count becomes 1,219.

The Windows checkout test initially failed twice because native Python subprocess resolution selected System32/bash.exe (broken WSL) even when the calling shell was Git Bash. Pass the resolved Bash path from the caller explicitly to Python. Actual full fixture after change: exit 0, real symlink rejected as placeholder, regular exact blob accepted, tampered bytes rejected. This fixes the fixture execution portability, not all native bootstrap materialization failures. Bootstrap unified contract shell syntax preflight also passes but does not qualify HIR memory behavior.

Retained fixture output SHA-256: 362b5c8d5c2e507d317f6d036489aefdd96f8a174dacfe8a462bc312d42af049. Test database final XXH3: 941b17705c79400f. Independent byte comparison verifies exact one string replacement and preservation of every other byte.

## Platform per-item re-registration

The pinned platform index contains 358 distinct lane/source intents, including 103 Linux-generic records. The deferred manifest expands each generic record into separate Linux x86 and ARM follow-ups, yielding 461 unique target/kind/source-identity tasks. At readiness, revalidate the canonical identity and current status, allocate a fresh TODO ID (never reuse or overwrite an existing ID), link parent TODO and immutable platform receipt, and retain the original tracker lifecycle. A historical fixed source gets a requalification task, not a reopened bug. For macOS choose the matching architecture from the source evidence; if both are required, qualify each explicitly before closing. No TODO allocation or platform unblocking before exact native/QEMU admission.

Manifest: inputs_2026-12-07/platform_followup_manifest.sdn.
