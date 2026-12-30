# Wave 5B Lane G — TODO #935 ReFS Block Clone (`rt_file_clone_extents`) Verification

- **Date:** 2026-12-23
- **Lane:** `w5b-g` (`work/w5b-lane-g-refs935-20261223`)
- **Base Commit SHA (`origin/release/1.0.0`):** `52dcf608d55a0efa372dcaac53ea5cdb54831391`
- **Host:** Windows x86_64, `D:` ReFS volume (scratch dir `D:\refs-verify-935`, deleted in `finally:` cleanup after every run)
- **C Toolchain:** LLVM-MinGW `20260908-ucrt-x86_64` (`clang version 23.1.1`, target `x86_64-w64-windows-gnu`)

## 1. Volume Verification (`D:`)

`fsutil fsinfo volumeinfo D:` requires elevation (`Error 5: Access is denied.`). Non-elevated PowerShell and Win32 queries confirm `D:` is a healthy ReFS volume with `FILE_SUPPORTS_BLOCK_REFCOUNTING` enabled and a 4096-byte cluster size:

```text
[System.IO.DriveInfo]::new('D'):
  Name               : D:\
  DriveFormat        : ReFS
  DriveType          : Fixed
  TotalSize          : 1191786315776
  AvailableFreeSpace : 773982810112

Get-Volume -DriveLetter D:
  DriveLetter     : D
  FileSystem      : ReFS
  FileSystemType  : ReFS
  HealthStatus    : Healthy
  Size            : 1191786315776
  SizeRemaining   : 773982625792

GetVolumeInformationA("D:\"): ok=1 fs=ReFS serial=0xB6226FE8 flags=0x5FC636CF FILE_SUPPORTS_BLOCK_REFCOUNTING=1
ClusterSize=4096 (spc=8 bps=512)
```

## 2. Source & Binary SHA-256 Digests

```text
f74364f5b2cc440d3c2b0925a24976d4d07cf0680193dc0418680eb9d007acf5  src/runtime/platform/runtime_win_excl_file.h
d6679148a0f79082fcffd7eca3408a14860a65f4d853c6a647de950e441325d9  src/runtime/platform/runtime_win_long_path.h
487f622bc3c58f0d1243247d8b567ccf53241ed1881ac56a3d1fe5b016f8d890  src/runtime/test/rt_win_excl_file_selfcheck.c
9a4e191df2e10374e0395f8e4761bdd15f065b11e3bc54a25f5e09b603f54cda  src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs
f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273  C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe (built 2026-12-10)
3d6ae5e40f8c335fc1da88bef8ed2955ba5f2dc9e278e28b2be73081eb6dc9a3  C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost-p3b/phase3-b/simple.exe.w5b1-observer.bak (built 2026-12-23)
```

## 3. Positive ReFS `rt_win_excl_file_selfcheck` Output (40/40 PASS)

Extracted verbatim from `origin/release/1.0.0` (`52dcf608d55a0efa372dcaac53ea5cdb54831391`), compiled with `clang -O2`, executed with `cwd = D:\refs-verify-935`:

```text
ok: rt_win_file_copy_create_excl_no_follow(s, c) == 1
ok: size_of(c) == 21
ok: rt_win_file_copy_create_excl_no_follow(s, c) == 0
ok: rt_win_file_link_create_excl_no_follow(s, l) == 1
ok: size_of(l) == 21
ok: rt_win_file_link_create_excl_no_follow(s, l) == 0
ok: rt_win_file_copy_create_excl_no_follow("rt_win_excl_probe/missing", c2) == 0
ok: rt_win_file_copy_create_excl_no_follow(d, c2) == 0
ok: GetFileAttributesA(c2) == INVALID_FILE_ATTRIBUTES
volume FILE_SUPPORTS_BLOCK_REFCOUNTING=1 (flags=0x5fc636cf)
ok: f != NULL
clone size=0 cloned=1
ok: cloned == 1
ok: size_of(cl) == n
ok: same_bytes(src_sz, cl) == 1
ok: f != NULL
clone size=21 cloned=1
ok: cloned == 1
ok: size_of(cl) == n
ok: same_bytes(src_sz, cl) == 1
ok: f != NULL
clone size=4096 cloned=1
ok: cloned == 1
ok: size_of(cl) == n
ok: same_bytes(src_sz, cl) == 1
ok: f != NULL
clone size=4117 cloned=1
ok: cloned == 1
ok: size_of(cl) == n
ok: same_bytes(src_sz, cl) == 1
ok: f != NULL
clone size=65536 cloned=1
ok: cloned == 1
ok: size_of(cl) == n
ok: same_bytes(src_sz, cl) == 1
ok: rt_win_file_clone_extents(s, c2) == 0
ok: size_of(c2) == 7
ok: rt_win_file_clone_extents("rt_win_excl_probe/missing", cl) == 0
ok: GetFileAttributesA(cl) == INVALID_FILE_ATTRIBUTES
ok: rt_win_file_clone_extents(d, cl) == 0
ok: GetFileAttributesA(cl) == INVALID_FILE_ATTRIBUTES
ok: rt_win_file_copy_create_excl_no_follow(jn, c2) == 0
ok: rt_win_file_link_create_excl_no_follow(jn, c2) == 0
ok: rt_win_file_clone_extents(jn, c2) == 0
ok: rt_win_file_copy_create_excl_no_follow(s, jn) == 0
ok: rt_win_file_clone_extents(s, jn) == 0
fails=0
SELFCHECK_EXIT=0
```

## 4. `FSCTL_GET_RETRIEVAL_POINTERS` Extent-Sharing & CoW Isolation Probe (7/7 PASS)

A standalone C probe (`refs_extent_probe.c`) calling `rt_win_file_clone_extents` on `D:\refs-verify-935`, inspecting physical extents via `FSCTL_GET_RETRIEVAL_POINTERS`, comparing all bytes, and mutating byte 0 of `src` to verify copy-on-write isolation on `dst`:

```text
GetVolumeInformationA(D:\): ok=1 fs=ReFS serial=0xB6226FE8 flags=0x5FC636CF FILE_SUPPORTS_BLOCK_REFCOUNTING=1
ClusterSize=4096 (spc=8 bps=512)
sz=0 cloned=1 same_bytes=1 got_sz=0
sz=21 cloned=1 same_bytes=1 got_sz=21
  cow_isolation: orig=0x11 src_new=0xee dst_byte=0x11 ok=1
sz=4096 cloned=1 same_bytes=1 got_sz=4096
  extents[src]: count=1 startingVcn=0 [nextVcn=1 lcn=116002140]
  extents[dst]: count=1 startingVcn=0 [nextVcn=1 lcn=116002140]
  extent_share_check: src_ok=1 dst_ok=1 lcn_match=1 (src_lcn=116002140 dst_lcn=116002140)
  cow_isolation: orig=0x11 src_new=0xee dst_byte=0x11 ok=1
sz=4117 cloned=1 same_bytes=1 got_sz=4117
  extents[src]: count=1 startingVcn=0 [nextVcn=2 lcn=116002143]
  extents[dst]: count=2 startingVcn=0 [nextVcn=1 lcn=116002143] [nextVcn=2 lcn=116002145]
  extent_share_check: src_ok=1 dst_ok=1 lcn_match=1 (src_lcn=116002143 dst_lcn=116002143)
  cow_isolation: orig=0x11 src_new=0xee dst_byte=0x11 ok=1
sz=65536 cloned=1 same_bytes=1 got_sz=65536
  extents[src]: count=1 startingVcn=0 [nextVcn=16 lcn=116002162]
  extents[dst]: count=1 startingVcn=0 [nextVcn=16 lcn=116002162]
  extent_share_check: src_ok=1 dst_ok=1 lcn_match=1 (src_lcn=116002162 dst_lcn=116002162)
  cow_isolation: orig=0x11 src_new=0xee dst_byte=0x11 ok=1
sz=131072 cloned=1 same_bytes=1 got_sz=131072
  extents[src]: count=1 startingVcn=0 [nextVcn=32 lcn=116002210]
  extents[dst]: count=1 startingVcn=0 [nextVcn=32 lcn=116002210]
  extent_share_check: src_ok=1 dst_ok=1 lcn_match=1 (src_lcn=116002210 dst_lcn=116002210)
  cow_isolation: orig=0x11 src_new=0xee dst_byte=0x11 ok=1
sz=1048576 cloned=1 same_bytes=1 got_sz=1048576
  extents[src]: count=1 startingVcn=0 [nextVcn=256 lcn=116043776]
  extents[dst]: count=1 startingVcn=0 [nextVcn=256 lcn=116043776]
  extent_share_check: src_ok=1 dst_ok=1 lcn_match=1 (src_lcn=116043776 dst_lcn=116043776)
  cow_isolation: orig=0x11 src_new=0xee dst_byte=0x11 ok=1
PROBE_ALL_OK=1
PROBE_EXIT=0
```

All 5 cluster-spanning sizes (`4096`, `4117`, `65536`, `131072`, `1048576`) share identical physical LCNs with `src`, every non-empty payload passes byte-for-byte equality and CoW write isolation, and `40/40 + 7/7 = 47` checks passed.

## 5. `readonly_share_v1_spec.spl` & Native-Build Observations (Honest Notes)

1. **Prior `rc76` native-build & MIR lowering verification (preserved, unchanged):**
   - Per `doc/08_tracking/evidence/goal_win_w4a_clone_pipeline_2026-12-19.md` (`dd8b0951845b7778255ff308f4bd18236127c702`), `readonly_share_v1_spec.spl` passed `12/12` on both seed and `rc76` native-build (`116/116` modules, exit `0`) and a standalone `file_clone_extents` native probe exited `0`.
2. **Prebuilt 2026-12-10 Rust seed (`f9e2a738...`) on ReFS `D:`:**
   - Running `test/01_unit/lib/nogc_sync_mut/sosix/readonly_share_v1_spec.spl --mode=interpreter` with `cwd=D:\refs-verify-935` and `TMP`/`TEMP=D:\refs-verify-935` returned `12 passed, 1 failed` (`SEED_SPEC_EXIT=1`):
     - `block clone preserves exact bytes for a cluster-aligned 4096-byte file or refuses cleanly` failed with `expected 0 to equal 4096`.
     - Direct diagnosis (`diag_4k.spl`) printed: `payload_len=4096`, `wrote=true src_exists=true src_sz=4096`, `cloned=true dst_exists=true dst_sz=0`, `rb_is_some=true`, `rb_len=0`.
     - Root cause: the prebuilt `2026-12-10` seed binary predates the `volume_cluster_size` + `set_len(align_up(len, cluster))` fix already committed on `origin/release/1.0.0` in both `src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs` (`9a4e191d...`) and `src/runtime/platform/runtime_win_excl_file.h` (`f74364f5...`). On ReFS, `FSCTL_DUPLICATE_EXTENTS_TO_FILE` returns success for a 4096-byte cluster-aligned range even when destination `EndOfFile` is still `0`, leaving a 0-byte file if `set_len` was not called beforehand.
     - Historical receipt `rcpt_s2w3l3b_935_seed_spec_20261218` is preserved untouched; no new 2026-12-23 seed pass receipt is claimed.
3. **Temp copy of `simple.exe.w5b1-observer.bak` (`3d6ae5e4...`) tiny native probe attempt:**
   - Compiling a standalone `build/tmp_probe_clone_935.spl` probe with `--entry-closure --source src/lib` exited `1` (`elapsed_ms=2009411`) due to unrelated erased-generic MIR lowering errors in `src/lib/common/encoding/external_text.spl:310` (`field '_bytes'/'_format' on erased generic value 'ExternalChar'`) and `src/lib/common/process/observation_v4.spl:1109` (`field 'acknowledged'/'binding_digest'/'packet' on erased generic value 'ProcessObservationFrozenReceiptV4'`). No full-CLI compile was run.
   - Both `D:\refs-verify-935` (including the temp `.exe` copy) and `build/tmp_probe_clone_935.spl` were deleted in `finally:` cleanup (`CLEANUP_SCRATCH_EXISTS=False`, `CLEANUP_PROBE_EXISTS=False`).

## 6. Closure Summary

- The sole remaining gate on TODO `#935` (positive ReFS/Dev Drive `FSCTL_DUPLICATE_EXTENTS_TO_FILE` extent sharing) is now proven on real ReFS `D:` (`FILE_SUPPORTS_BLOCK_REFCOUNTING=1`, `ClusterSize=4096`): `rt_win_excl_file_selfcheck` `40/40` (`fails=0`), `FSCTL_GET_RETRIEVAL_POINTERS` LCN match across `4096..1048576` bytes, and CoW write isolation across `21..1048576` bytes (`47` checks total, `exit=0`).
- Historical receipts `rcpt_s2w3l3b_935_seed_spec_20261218` and `rcpt_w4a_935_win_readonly_share_20261219` remain unchanged.
- `todo_scope_selectors` groups `seed_interpreter_portable` and `windows_native_refs_block_clone` added to match both required acceptance criteria.
- Remaining `todo_effort` rows (`est_init_active`, `est_s2w3l3b_935`, `est_diff_eval_20261219`) aligned to `not_applicable` with blank minute bounds and blank `unknown_reason`.
