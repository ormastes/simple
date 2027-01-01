# Wave I Phase 2 Stage-2 LLVM Closures (2027-01-01)

## Admitted Stage-2 LLVM Binary
- **Path:** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
- **Candidate SHA-256:** `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
- **Source SHA:** `6082bb045e6572be1eb6aca7aac008ec0be2198d` (includes `#22827`, `#22831`, `#22836`, `#22840`, `#22841`, `#22844`, `#22845`)
- **Build & Admission:** `2062` rebuilt, `0` failed; sanity + tombstone (`0` references) + `7/7` forms + `phase2-runtime-capsules` PASS; preserved at `/home/yoon/dev/wt-rel100-wA-lane1/build/bootstrap/pinned-src/pinned-6082bb045e65/build/phase_snapshots/phase1_1798767885_phase2_1798773038/simple`.
- **Host Environment:** `linux_x86_64`

---

## Closed Bugs (4 — 2 P1 + 2 P2, `verification_pending -> closed`, `allowed_common_global`)

### 1. `dbfs_fsync_ok_after_failed_write_2026-12-31` (P1 — PR `#22844`)
- **Probe:** Standalone native LLVM binary (`b1_dbfs_failed_write.bin`) built via `"$S2" native-build --backend llvm --source src/lib --entry-closure` covering all 8 cases of `test/02_integration/storage/dbfs/dbfs_failed_write_spec.spl` (`R1..R8`) and all 3 cases of `test/02_integration/storage/dbfs/dbfs_failed_write_prevention_spec.spl` (`P1..P3`).
- **Execution (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v`):**
  - `B1_BUILD_RC=0`, `B1_RUN_RC=0`
  - `R1_DONE..R8_DONE fails=0`, `P1_DONE..P3_DONE fails=0`, `B1_ALL_DONE total_fails=0`
  - Elapsed: `0:00.07`, Max RSS: `19,048 kB` (previously SIGSEGV `RUN_RC=139` at `0x66` before `#22844`).
- **Specs:** `test/02_integration/storage/dbfs/dbfs_failed_write_spec.spl` + `test/02_integration/storage/dbfs/dbfs_failed_write_prevention_spec.spl`.

### 2. `dbfs_non_ascii_name_makes_volume_corrupt_2026-12-31` (P1 — PR `#22844`)
- **Probe:** Standalone native LLVM binary (`b2_dbfs_non_ascii.bin`) built via `"$S2" native-build --backend llvm --source src/lib --entry-closure` covering all 4 cases of `test/02_integration/storage/dbfs/dbfs_non_ascii_names_spec.spl` (`R1..R4`) and all 3 cases of `test/02_integration/storage/dbfs/dbfs_non_ascii_names_prevention_spec.spl` (`P1..P3`).
- **Execution (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v`):**
  - `B2_BUILD_RC=0`, `B2_RUN_RC=0`
  - `R1_DONE..R4_DONE fails=0`, `P1_DONE..P3_DONE fails=0`, `B2_ALL_DONE total_fails=0`
  - Elapsed: `0:00.01`, Max RSS: `3,816 kB` (previously SIGSEGV `RUN_RC=139` at `0x63` before `#22844`).
- **Specs:** `test/02_integration/storage/dbfs/dbfs_non_ascii_names_spec.spl` + `test/02_integration/storage/dbfs/dbfs_non_ascii_names_prevention_spec.spl`.

### 3. `check_of_compiler_file_needs_over_8_gb_2026-12-31` (P2 — PR `#22845`)
- **Command (100% Cold Cache):** `/usr/bin/time -v timeout 1200 env SIMPLE_LIB=src XDG_CACHE_HOME=<fresh_dir> "$S2" check src/compiler/20.hir/hir_lowering/statements.spl`
  - Result: `done=369 total=369 remaining=0 succeeded=369 cached=0 failed=0`
  - `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))`
  - Elapsed: `11:01.39`, **Max RSS: `3,520,084 kB` (~3.36 GiB)** vs `>8 GiB` cgroup OOM at module `241/368` before `#22845`, `B3_FULL_COLD_RC=0`.
- **Command (100% Warm Cache):** `369/369` cached
  - `✓ Semantic check passed with complete syntax and semantic coverage (1 file(s))`
  - Elapsed: `3:25.32`, **Max RSS: `3,121,524 kB` (~2.98 GiB)**, `B3_FULL_WARM_RC=0`.
- **Diagnostic Sanity (`b3_type_error.spl`):** Confirmed streaming Check mode still emits full target diagnostics: `[typecheck] build.wI_phase2_probes.b3_type_error: 2:5: error[E1003] [E-RETURN-TYPE]`, `B3_DIAG_RC=1`.
- **Specs:** `test/01_unit/compiler/driver/check_single_file_streaming_hir_repro_spec.spl` + `test/01_unit/compiler/driver/check_single_file_streaming_hir_prevention_spec.spl`.

### 4. `native_matched_result_never_freed_2026-12-31` (P2 — PR `#22831`)
- **Reproducer Probe (`b5_repro.bin`, `B5_REPRO_BUILD_RC=0`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  - All 11 modes (`mode=0..10`) at **300,000 rounds**: `rc=0`, flat **Max RSS `1,624–2,372 kB`** (`0:00.01–0:00.13`)
  - All 11 modes (`mode=0..10`) at **1,200,000 rounds**: `rc=0`, flat **Max RSS `1,860–2,372 kB`** (`0:00.05–0:00.53`) vs `37–621 MB` before `#22831`!
- **Prevention Probe (`b5_prev.bin`, `B5_PREV_BUILD_RC=0`, `SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1 MALLOC_PERTURB_=165`):**
  - All 11 prevention cases (`case=0..10`): `rc=0`, exact outputs (`case0:3067560` .. `case10:keep_trim_start_11111|...`).
- **RC=3 Prevention Probe (`b5_prev_rc3.bin`, `B5_PREV_RC3_BUILD_RC=0`, `SIMPLE_NATIVE_TEXT_RC=3`):**
  - All 4 cases (`case=0..3`): `rc=0`, exact outputs (`rc3_0:644445` .. `rc3_victim:[rc3_vic_10001]`), Max RSS `2,116–10,052 kB`.
- **Specs:** `test/01_unit/compiler/mir/native_matched_result_never_freed_repro_spec.spl` + `test/01_unit/compiler/mir/native_matched_result_never_freed_prevention_spec.spl`.

---

## Honestly Held `verification_pending` (1 Bug — Multi-Module `file -> obj` Regression Caught Live)

### 5. `struct_cycle_through_trait_object_copied_whole_2026-12-31` (P2 — PR `#22827`)
- **Single-module & 2-module probes — ALL PASSED (linear O(N) RSS & time):**
  - `b4_repro_exact_def` (300 links): `299`, `0:00.00`, `2,176 kB` (`RC=0`)
  - `b4_repro_exact_rc3` (300 links, `RC=3`): `299`, `0:00.00`, `1,856 kB` (`RC=0`)
  - `b4_repro_1500_def` / `rc3`: `1499,1500,1124250,1`, `0:00.01–0:00.02`, `5,440–5,696 kB` (`RC=0`)
  - `b4_prev_mixed`, `b4_prev_containers`, `b4_prev_rc3`, `b4_prev_self`, `b4_prev_3hop`, `b4_hidden`: all `RC=0`, `0:00.00–0:00.01`, `1,608–7,440 kB`.
- **HOWEVER, 4-module `file -> obj` probe (`b4_4mod`, N=800 links built via `"$S2" native-build --backend llvm --source build/wI_phase2_probes/b4_4mod --entry-closure`) STILL copied quadratically:**
  - `BUILD_RC=0`, `RUN_RC=0`, stdout `799`, **Elapsed `0:07.14`**, **Max RSS `1,798,288 kB` (~1.71 GiB)** (vs `4,160 kB` in whole-program `native_modules_output`).
  - Under real per-file `file -> obj` separate compilation, cross-module `impl Tr for B` visibility is incomplete across per-file worker units, so the cyclic trait-object copy stop does not trigger for the 4-module graph.
- **Decision:** Honestly held `verification_pending` until cross-module `file -> obj` trait-impl cycle visibility is propagated across worker boundaries and re-verified live on Stage-2.
