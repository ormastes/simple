# The spl-tree fingerprint memo parses in a small native binary but is "malformed" inside the Stage 2 compiler

- **Id:** spl_fp_memo_parse_fails_only_in_stage2_compiler_2026-11-30
- **Severity:** P2 (blocks a ~1.5 s warm native-build win) — **Status:** open
- **Observed:** 2026-11-30, Linux aarch64, perf wave Lane D
- **Code:** local branch `work/perf-native-build-warm-path-20261130` (not
  landed), commits `62faa87e9cb`, `2d47059fb93`, `45458dd2dc1`. Files:
  `src/compiler/80.driver/driver_build/spl_tree_fp_memo_v1.spl` (new) and
  `native_build_spl_tree_fingerprint` in
  `src/compiler/80.driver/driver_build/incremental.spl`. Spec:
  `test/01_unit/compiler/driver/spl_tree_fp_memo_spec.spl`.

## Background

`native_noop_request_v1` folds the compiler and stdlib source fingerprints
into the producer identity. Every warm hello `native-build` therefore
re-hashes all 12,861 `.spl` files under `src/lib` and `src/compiler`
(113 MB, about 60 MB/s with the runtime sha256). That is about 1.6 s of a
1.84 s build. F1 of the same lane (`host_arch` probes `uname` once) was split
out as PR #13112.

F2 added a stat memo, `build/.spl_tree_fp_memo/<root>.memo`. Each row is
path, descriptor snapshot (dev, inode, size, mtime_ns, ctime_ns) and sha256.
The memo is sealed by a `.sha256` sidecar. A row's digest is reused only when
the snapshot is identical and both timestamps are older than the memo's
pre-walk reference time minus 2 s (git's racy rule).

## Symptom

With `SIMPLE_SPL_FP_MEMO_TRACE=1`, Stage 2 `0bfcd401ef8eb1af` (built from
`45458dd2dc1` by `bootstrap-from-scratch.sh --full-bootstrap
--stop-after-stage2 --mode=dynload --jobs=5`) prints this on three
consecutive warm hello builds:

```
run 1: [spl-fp-memo] root=src/lib load=no-seal   entries=0 files=9979 rehashed=9979 stored=true rss_kib=73340->178872
run 2: [spl-fp-memo] root=src/lib load=malformed entries=0 files=9979 rehashed=9979 stored=true rss_kib=77128->195680
run 3: [spl-fp-memo] root=src/lib load=malformed entries=0 files=9979 rehashed=9979 stored=true rss_kib=77136->195680
```

`src/compiler` and `src/compiler/10.frontend` show the same pattern. The
seal matches, so the file bytes are exactly what was written. Then
`spl_fp_memo_parse_v1` returns `None`.

## Why this points at the compiler binary, not the memo

- A ~10-module native probe (`build/lane_d/walkprobe.spl`) built by Stage 2
  `d1301a2f…` from the same module source loaded a memo written by the Stage
  2 compiler (`loaded=true entries=2883`). On its own second walk it
  rehashed 0 of 2,883 files.
- A memo-only probe loaded 9,979 of 9,979 entries and trusted all of them,
  with load taking 123 ms.
- The two memos written by consecutive compiler runs differ only in the
  `ref_ns=` header line, so the content is deterministic.
- The parser is plain text code: `split("\n")`, `slice(4)`,
  `starts_with`/`substring`, `parse_i64()` round-trip, `split("\t")`, and
  `byte_len() == 64`. It runs the same inputs in both binaries and only the
  1,700-module dynload-built compiler rejects them.

The first Stage 2 (`e555a348`) had a separate, real defect: its
whole-body check used `hash_text`. It was replaced by the sha256 sidecar.
After that change the failure moved from the check to the parse.

Suspects, unverified:
1. A co-compiled same-signature collision. The build warns: "130 function
   name(s) have co-compiled definitions across modules with the SAME
   signature … one silently wins". A helper reached from `parse_i64`,
   `split`, `slice` or `substring` may resolve to a different body.
2. A text-method lowering that differs between `--mode=dynload` and
   `one-binary`.

## RSS (separate finding)

Even when every file is rehashed, the `src/lib` walk raises RSS by
105-118 MB (73 → 179-196 MB). A warm build of the before binary peaks at
73-99 MB in total. The extra memory comes from the per-file descriptor
snapshot path. Each file costs `file_open`, `rt_alloc(80)`, and a
`Result<DescriptorFileStatV1>` plus `Some(SplFpStatV1)`; the key strings
come on top. That works out to roughly 10 KB retained per file, so these
allocations are apparently never reclaimed. The per-walk
`[SplFpMemoEntryV1]` array was already removed in `45458dd2dc1` and did not
change this. Any fix must keep the warm-build RSS within +10 MB of
baseline.

## Next steps

1. Bisect the parse inside the compiler. The trace hook is already in
   `45458dd2dc1`: add a reason per `return None` in
   `spl_fp_memo_parse_v1` (header, count, row, field) and rebuild once.
2. Measure per-file RSS of `descriptor_stat_snapshot_v1` + `file_open` in a
   probe. If it is retained, use a single runtime call that returns stat
   fields without boxed intermediates, or a per-walk reusable buffer.
3. Acceptance: on a warm hello build the memo hits (`rehashed` close to 0),
   warm wall time is below the before binary, and RSS is within +10 MB of
   before. Prove a touched file still invalidates: editing
   `src/lib/common/base_encoding.spl` gave `rebuilt 1` and a new digest
   matching `sha256sum`.
