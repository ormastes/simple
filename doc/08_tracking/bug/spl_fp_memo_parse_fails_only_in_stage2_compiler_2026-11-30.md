# The spl-tree fingerprint memo parses in a small native binary but is "malformed" inside the Stage 2 compiler

- **Id:** spl_fp_memo_parse_fails_only_in_stage2_compiler_2026-11-30
- **Severity:** P2 (blocks a ~1.5 s warm native-build win) — **Status:** root-caused, worked around; RSS within +3 MB (2026-12-01, round 3)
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
73-99 MB in total. The per-walk `[SplFpMemoEntryV1]` array was already
removed in `45458dd2dc1` and did not change this. Any fix must keep the
warm-build RSS within +10 MB of baseline.

**Attribution (Lane E, 2026-12-01).** The descriptor path is NOT the main
cost, and nothing leaks a handle or buffer. Stage 2 `stage2_v3` (Rust
runtime), `src/lib` = 9,992 files, VmRSS read under gdb at phase
boundaries of `native_build_spl_tree_fingerprint`:

| phase | RSS delta | per file |
|---|---|---|
| memo load + parse (malformed) | +13.4 MB | — |
| walk: stat + hash + line | +38.1 MB | 3.8 KB |
| rows pass: re-stat + key/row strings | +51.3 MB | 5.1 KB |
| render + seal + write + final join | +24.4 MB | — |

The base walker (no memo, before binary `lane_c/stage2_simple`) retains
~1.4 KB/file, about 14 MB for `src/lib`. So ~100 MB of the 113 MB is
string temporaries built by the memo code (stat key, rows, render), which
the native runtimes never reclaim. Per-call retention in the C runtime
(9,992 calls, linear at 10x). The committed native probe
`test/05_perf/io/stat_walk_rss_probe.spl` measures `file_open`+`file_close`
at 0 B, `descriptor_stat_snapshot_v1` at 255-262 B (struct in `Result`),
and the base walker line at 1,113 B. A scratch probe, not committed,
measured `rt_alloc`/`rt_free` at 2 B, the digest string at 136 B and a
two-part interpolation at 376 B. The boxing-free
`descriptor_stat_snapshot_into_v1` (one reused buffer) retains 0-4 B/call.
For the memo walker's two stat passes that is an estimated ~5 MB of the
113 MB. The estimate applies the C-runtime rate and is not measured in
Stage 2 (Rust runtime). The larger lever is a
transient scope per file: the base walker line drops 1,113 → 402 B/file
with `transient_scope_begin`/`transient_promote`/`transient_scope_end`
(probe mode 10; the kept lines read back with the same total bytes as
mode 8). That is untested inside a live build session heap.

## Next steps

1. Bisect the parse inside the compiler. The trace hook is already in
   `45458dd2dc1`: add a reason per `return None` in
   `spl_fp_memo_parse_v1` (header, count, row, field) and rebuild once.
2. Measured (see Attribution above). The memo walker should stat through
   `descriptor_stat_snapshot_into_v1` with one buffer per walk, keep the stat
   key as integers instead of building strings, drop the second stat pass,
   and wrap each file's work in a transient scope.
3. Acceptance: on a warm hello build the memo hits (`rehashed` close to 0),
   warm wall time is below the before binary, and RSS is within +10 MB of
   before. Prove a touched file still invalidates: editing
   `src/lib/common/base_encoding.spl` gave `rebuilt 1` and a new digest
   matching `sha256sum`.

## Resolution (2026-12-01, Lane G)

Root cause: in the Stage 2 compiler, `digits.parse_i64()` in
`_spl_fp_decimal_v1` calls the free function `lib.common.text.parse_i64`
(text -> i64), and `lines.slice(4)` lowers to `rt_slice_text_bytes`. See
`text_parse_i64_method_binds_free_fn_in_stage2_2026-12-01.md`. The memo now
parses decimals with a `byte_at` loop and walks rows by index. Each
rejection reports `load=malformed:<check> line=<n>`.

Warm hello `native-build`, 5 alternating runs on aarch64. The before binary
is Lane C `7f05eeac` (no F1/F2); the after binary is `5283b3d7`:

| | wall s | max RSS MB | memo |
|---|---|---|---|
| before | 1.82-1.87 | 73 | none |
| after | 1.51-1.56 | 127-128 | 12,894/12,894 hits, 0 rehashed |

The after binary also carries F1 (#13112), so the 0.31 s gain is F1 and F2
together. Against `0bfcd401` (F1 plus the memo that never loaded), the after
binary is 2.32-2.35 s -> 1.48-1.61 s.

RSS is still open. Peak memory is +54 MB over before; the memo load and the
stat walk split it about evenly:

| root | memo load | stat walk |
|---|---|---|
| `src/lib` | +22.7 MB | +33.7 MB |
| `src/compiler` | +6.4 MB | +10.7 MB |

- **Memo load:** inside the memo fence. About half of it is read, hash and
  split before any row is parsed: a resealed memo that is rejected at the
  count check already costs +14 MB.
- **Stat walk:** the descriptor-stat path; Lane E is working on it.

### Round 2 (2026-12-01): zero-copy load, one stat buffer

The memo (schema v2, eight fields per row) is now validated and read in
place by byte offset: no `split`, no per-row strings or structs; a hit
allocates only its 64-byte digest. The walk uses one buffer for every stat
(`descriptor_stat_snapshot_into_v1`, #13209/#13292). Stage 2 `da29f6b2` was
built from release/1.0.0 at `e31b8472cb2`; the tip now builds. Warm hello,
5 alternating runs:

| binary | wall s | max RSS MB |
|---|---|---|
| before `7f05eeac` | 1.97-2.24 | 72.3-73.3 |
| after `da29f6b2` | 0.51-0.54 | 88.5-88.9 |

The wall time is now 4x lower, but RSS is still +15.6 MB against the +10 MB
target. Per-phase RSS split (warm, KiB, from the trace):

| root | memo load | walk (stat + lookup + manifest) |
|---|---|---|
| `src/compiler` (2,887) | +2,736 | +4,696 |
| `src/lib` (10,015) | +9,604 | +15,196 |
| `src/compiler/10.frontend` (226) | +56 | +1,252 |

The before binary has no trace, so its own walk cost cannot be subtracted
here. Its whole run peaks at 73 MB, starting from the same ~41 MB.

Remaining suspects, unmeasured:
- **`src/lib` load:** about four copies of the 2.3 MB memo: the
  read-to-text conversion and the sidecar seal's file hash.
- **Walk:** about 1.5 KB per file. Each file's `file_open` path conversion
  and its manifest line (`path|size|digest`) are never freed. The manifest
  line is kept in both binaries.
- **Cold walk (no memo):** +72 MB for `src/lib`. That is the rehash plus
  the second stat pass for the rewrite.

### Round 3 (2026-12-01): no struct arguments, one direct read

A native RSS probe found two more retained costs:
- the lookups' `SplFpMemoV1` argument cost ~105 B per call
  (`native_struct_arg_per_call_leak_2026-12-01.md`);
- `file_read_nullable` retained ~4x the memo size.

Lookups now take the memo text and its length, and the memo is read once
through the bounded no-follow read. Stage 2 `67d65eaf` was built from
`a3e583d09f6`. Warm hello, 5 alternating runs:

| binary | wall s | max RSS MB |
|---|---|---|
| before `7f05eeac` | 1.87-2.70 | 72.8-73.2 |
| after `67d65eaf` | 0.45-0.69 (median 0.50) | 75.9-76.3 |

All 12,894 files hit the memo. Per phase (KiB): `src/compiler` load +596 and
walk +4,092; `src/lib` load +2,224 and walk +13,240. The walk's remainder is
mostly the manifest lines and digest strings, which the before binary also
builds. The slowest after run (0.69 s) coincided with a slow before run
(2.70 s) under host load.
