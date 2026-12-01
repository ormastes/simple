# Disk-backed exact offline installation

Offline snapshot installation shares the online archive admission profile (512 MiB compressed, 1 GiB expanded, bounded file count). Objects at or below 16 MiB retain the existing buffered path and 64 MiB expansion ceiling. Larger objects use the same verified spool, streaming archive validation, private staging and generation activation as HTTPS installation.

Only `objects/sha256/<signed-lowercase-sha256>.spk` beneath an explicitly selected real local snapshot directory can supply bytes. The retained under-root opener rejects symlink traversal and nonregular objects on Windows/Linux. It captures a bounded file owner; opening alone establishes neither digest correctness nor archive validity. Stable trusted root ancestors remain a caller requirement.

The local provider copies at most 64 KiB per read, checks retained identity through completion, and closes the source on success and failure. The shared private spool verifies exact signed length and SHA-256, closes/syncs its writer, reopens and independently hashes stored bytes, and checks current policy and snapshot floor before returning verified content. Every transfer or verification error closes the spool through its fixed-file cleanup owner. No URL resolution, HTTP fallback, extraction or execution occurs during the copy.

Streaming stage subsequently validates descriptor, payload integrity, target and archive bounds before activation. Policy is checked again by the existing activation owner. A different object, short source, local drift, expired policy or digest mismatch cannot become a successful installation.

The independent [signed snapshot fixture](../../../../test/fixtures/pkg/verify_offline_stream_install.py)
exercised the Windows client built from `d467f495a90` (binary SHA-256
`dfe2eba529a02a7c12da26a66134b55f7c8643790116cbb22bf1e2073a6a2eee`).
It installed 17,833,143 compressed bytes and checked the installed payload
against an independent tar reader. A warm run succeeded with the signed archive
temporarily absent and preserved the activation pointer bytes and timestamp.
A changed byte triggered `package-spool-sha256-mismatch` and left no active
generation or installed payload in the fresh store. Focused retained-source
SSpec, Linux and wider platform qualification remain pending.
