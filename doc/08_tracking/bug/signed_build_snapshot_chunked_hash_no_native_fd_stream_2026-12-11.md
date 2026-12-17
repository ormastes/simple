# Signed-build snapshot: chunked Simple SHA-256 through the retained handle is ~800x slower than native

- **Severity:** P3 (perf; non-Linux snapshot reuse is disabled above 1 MiB
  until fixed)
- **Found:** 2026-12-11, lane sub4-remaining follow-up (`945ff79f560`)
- **Code:** `src/app/build/signed_build_artifact_snapshot.spl`
  (`_snapshot_digest_chunks_v1`; `signed_build_snapshot_feed_stream_v1` was
  removed 2026-12-12, no stream producer reads the snapshot)
- **Status:** verification_pending (Windows + Linux fixed; macOS still capped at 1 MiB, blocker mac_native_hash)

## Measurement (seed `bin/local/simple`, sha256 prefix `c51f041049ac5486`, aarch64 Linux)

| path | 4 MiB | 256 MiB |
|---|---|---|
| native `file_hash_sha256(path)` (old) | 1.11 s, 133 MB RSS | 2.89 s, 384 MB |
| 64 KiB `retained_file_read_exact_at` + `Sha256StreamV1` | >868 s (killed) | not run |
| native hash of `/proc/self/fd/<retained fd>` (Linux fix) | — | 1.94 s, 386 MB |

The cost is the pure-Simple SHA-256 stream plus per-byte `volatile_read_u8`
copies in `retained_file_read_at`, executed in the interpreter.

## Impact

- The Linux facade digest uses the `/proc/self/fd` native path and is fast.
- On non-Linux hosts the facade refuses artifacts above 1 MiB
  (`snapshot-hash-unavailable`, so the caller does FULL_BUILD) instead of
  hashing for hours.
- `signed_build_snapshot_feed_stream_v1` (the stream producer) used the same
  chunked path; it was removed on 2026-12-12 because nothing in src fed a
  stream from the snapshot.

## Fix direction

There is no native streaming hash over a file descriptor. Add one, for example
`rt_fd_sha256_hex(fd, offset, length)` in the C runtime and the Rust seed, or
a native `Sha256StreamV1.update` over a bulk descriptor read. Then route
`_snapshot_digest_chunks_v1` through it, and lift the 1 MiB non-Linux cap.

## Update 2026-12-17

- Windows: the facade hashes the pinned `<root>/artifact` natively; the 1 MiB
  cap is lifted there. No native handle-based hash exists, so the path hash is
  bracketed by before/after checks that the retained handle is unchanged and a
  fresh no-follow open under the root resolves to the same size and file
  identity (mismatch fails closed with `snapshot-changed`).
- Remaining race (documented in the source): the root is held as text, so a
  same-uid swap of the root directory only for the duration of the hash,
  restored before the second check, is not detected. Closing it needs a native
  fd/handle hash (`rt_fd_sha256_hex`-style).
- macOS and other hosts stay at the 1 MiB chunk cap and are unverified, so the
  bug is verification_pending, not closed. The >1 MiB specs only assert the
  digest on linux/windows; elsewhere they assert the fail-closed refusal.
