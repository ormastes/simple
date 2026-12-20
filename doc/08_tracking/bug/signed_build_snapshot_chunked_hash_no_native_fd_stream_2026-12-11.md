# Signed-build snapshot: chunked Simple SHA-256 through the retained handle is ~800x slower than native

- **Severity:** P3 (perf; non-Linux snapshot reuse is disabled above 1 MiB
  until fixed)
- **Found:** 2026-12-11, lane sub4-remaining follow-up (`945ff79f560`)
- **Code:** `src/app/build/signed_build_artifact_snapshot.spl`
  (`_snapshot_digest_chunks_v1`; `signed_build_snapshot_feed_stream_v1` was
  removed 2026-12-12, no stream producer reads the snapshot)
- **Status:** CLOSED (`fixed`, 2026-12-17; Linux `/proc/self/fd`, Windows pinned-path, and macOS pinned-path native SHA-256 verified)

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
- macOS (2026-12-17, `526e2b8687e25413eb7a00bc929d2757573034bc`): the facade now routes macOS
  through `_snapshot_digest_pinned_path_v1` (native `file_hash_sha256` bracketed
  by before/after retained-handle identity checks). Compiled natively via
  `native-build --backend llvm --entry-closure` (`cc3b1e9086a406a59ee5a683fa261084fe9df43a4cd8572265b63ae971c983fb`)
  on `macos_aarch64`:
  - `test/01_unit/app/build/signed_build_artifact_snapshot_spec.spl`: 3/3 passed (0.62s real, 40.3 MB max RSS)
  - `test/01_unit/app/build/signed_build_snapshot_hash_perf_spec.spl`: 1/1 passed (0.75s real, 78.0 MB max RSS, digest `e98f56eefb98ed46b033fc7953c29dc3c62d56b39a8bb5a922a0de152be42494`, `< 60 s`)
- Other hosts (neither Linux, Windows, nor macOS) stay at the 1 MiB chunk cap.
