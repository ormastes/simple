# Wave 4L Compiler, Crypto Audit, Force-Unwrap, and Workaround Spec Fixes (2026-12-27)

- **Branch:** `work/fix-todo-compiler-wave4l-20261227`
- **Base (`origin/release/1.0.0`):** `265f30d938`
- **Code/test commit (`source_sha`):** `d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`
- **Fresh local Rust seed (Wave 2C-8):** `d58be0c5c02cb036fd88553e7cf468568353ee309e307e83a5fb6d1967296b78`
- **Admitted Stage-2 pure-Simple binary (`rc.86`):** `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930` (built at `4c7b648b53`)
- **Memory-safety cap:** Every `simple` test/run/build command ran sequentially under `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0` with `SIMPLE_FILE_WORKERS=1` (zero phased HIR/MIR/OBJ builds).

## Target 1: TODO 1588 (`option_narrow_trait_field_native_spec.spl`)

- **Root cause:**
  1. `trait_opt` (`val active = self.alt; if active.is_none(): return -1; var parent = active; self.backend = parent`) was already fixed in `src/compiler/30.types/type_infer/inference_control.spl` by `dc5880b9fa` (`narrowed_unannotated_opt`), which postdates `rc.86` (`4c7b648b53`).
  2. `trait_opt_call` (`self.backend = self.pick_alt()`) was a stale pre-`E-OPTION-UNGUARDED-ASSIGN` fixture assigning an unguarded `Backend?` method-call return directly to a non-optional `Backend` field. Accepting an unguarded method call would weaken `E-OPTION-UNGUARDED-ASSIGN`.
- **Fix (`d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`):**
  - Updated `test/01_unit/compiler/codegen/fixtures/option_narrow_var_trait_field_trait_opt_call.spl` to `self.backend = self.pick_alt().unwrap()`.
  - Expanded `test/01_unit/compiler/driver/option_unguarded_assign_advisory_gate_spec.spl` to assert `trait_opt` passes, `trait_opt_call` passes, and an unguarded `self.backend = self.pick_alt()` is still rejected with `E-OPTION-UNGUARDED-ASSIGN`.
  - Added `test/01_unit/compiler/mir/option_narrow_trait_field_current_native_spec.spl` verifying all 5 positive fixtures (`var`, `val`, `trait_opt`, `trait_opt_call`, `guarded_none`) through the current tree's self-hosted MIR+LLVM pipeline.
- **Verification:**
  - `option_unguarded_assign_advisory_gate_spec.spl`: **9/9 PASS** (`MemoryMax=4G`, Wave 2C-8 seed).
  - `option_narrow_trait_field_current_native_spec.spl`: **1/1 PASS** (all 5 positive fixtures print `r=7`, `r=7`, `r=8`, `r=9`, `r=-1`).
  - `rc.86` (`SIMPLE_FILE_WORKERS=1`) on updated `trait_opt_call`: builds and prints `r=9` (`rc=0`), bringing `rc.86` to 6/7 (only `trait_opt` awaits a post-`dc5880b9fa` Stage-2 rebuild).
- **Status:** TODO `1588` and `option_narrow_trait_field_assign_empty_owner_2026-11-29.sdn` advanced `open -> verification_pending` (honestly NOT closed until Stage-2 binary rebuild passes 7/7).

## Target 2: TODO 448 (`scripts/audit/aes256-gcm-sffi-authority.shs`)

- **Root cause:** Commit `0d53279029` upgraded all three GCM decrypt functions in `src/lib/common/crypto/aes_gcm.spl` from hand-written XOR loops ending in `diff != 0` to `constant_time_compare_bytes(expected_tag, tag)` in `src/lib/common/crypto/constant_time.spl` (which uses an XOR/OR accumulator plus `black_box_is_zero(diff)` / `rt_black_box`), leaving the old grep in `scripts/audit/aes256-gcm-sffi-authority.shs` stale.
- **Fix (`d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`):**
  - Strengthened `scripts/audit/aes256-gcm-sffi-authority.shs` to assert `std.common.crypto.constant_time.{constant_time_compare_bytes}` import, all 3 `if not constant_time_compare_bytes(expected_tag, tag):` sites in `aes_gcm.spl`, and the XOR/OR accumulator + `black_box_is_zero(diff)` + `extern fn rt_black_box(value: i64) -> i64` in `constant_time.spl`.
- **Verification:**
  - `sh scripts/audit/aes256-gcm-sffi-authority.shs`: **PASS** (`rc=0`).
  - `sh scripts/audit/ssh-cipher-pure-boundary.shs`: **PASS** (`rc=0`).
  - `test/01_unit/lib/crypto/aes256_gcm_no_seed_extern_spec.spl`: **2/2 PASS** (`MemoryMax=4G`, Wave 2C-8 seed).
  - `test/01_unit/os/crypto/aes_modes_nist_spec.spl`: **22/22 PASS** (`MemoryMax=4G`, Wave 2C-8 seed).
  - `test/01_unit/lib/crypto/aes_gcm_common_kat_spec.spl`: **17/17 PASS** (`MemoryMax=4G`, Wave 2C-8 seed).
  - `test/fixtures/devhub/native_os_crypto_kat/main.spl` (`rc.86`, `SIMPLE_FILE_WORKERS=1`, `MemoryMax=4G`): **20/20 KAT checks PASS** (`KAT FAILURES 0`, `rc=0`, peak RSS `2294 MiB`, `3m03s`).
- **Status:** Recorded fresh passing receipts for all 5 criteria at `d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`; TODO `448` stays `verification_pending` pending `multi_platform` / Windows native replay (`os_crypto_native_failures_2026_10_31` `windows_native_run`) and Stage-4 pure-Simple CLI runner qualification per `algorithm_hardening_qualification_2026-11-03.md`.

## Target 3: TODO 1586 (`primitive_to_i64_collision.spl` and `enum_value_own_to_i64.spl`)

- **Root cause:** W10-D fixed local/simple-module enum receivers at `method_calls_literals.spl:5594`, but imported `std.*` enums (`use std.failsafe.core.{LogLevel}; val imported_owner = LogLevel.Info; imported_owner.to_i64()`) STILL fell through to `rt_to_int_dynamic` (exiting 1) at `method_calls_literals.spl:8101`: `mir_class_identity_raw` normalizes `std.failsafe.core.LogLevel` to `lib.failsafe.core.LogLevel`, whereas `enum_variant_index_q` is keyed by `runtime_name` (`std.failsafe.core.LogLevel`), so `self.enum_has_variants(enum_owner_key)` returned `false` and skipped the enum method lookup.
- **Fix (`d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`):**
  - Updated `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:8104` to also accept `self.enum_runtime_to_bare.has(enum_owner_key)` or `self.enum_has_variants(declared_owner.name)`.
  - Added the canonical `test/03_system/native/primitive_to_i64_collision.spl` native LLVM check (asserting exit 42) to `test/01_unit/compiler/mir/w10d_enum_receiver_own_methods_spec.spl`.
- **Verification:**
  - `test/01_unit/compiler/mir/w10d_enum_receiver_own_methods_spec.spl`: **4/4 PASS** (`MemoryMax=4G`, Wave 2C-8 seed), verifying `enum_value_own_to_i64.spl -> 8`, `imported_enum_method -> 5 6 8`, and `primitive_to_i64_collision.spl -> exit 42`.
- **Status:** TODO `1586` advanced `open -> verification_pending` and `native_primitive_to_i64_ufcs_collision_2026-07-24.sdn` updated at `verification_pending` (honestly awaits post-`d79c3f18c4` Stage-2/4 rebuild and Cranelift replay).

## Target 4: Wave 4K Follow-Up (`expr_dispatch.spl` force-unwrap `!`)

- **Fix (`d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`):**
  - Added missing `and not self.mir_type_is_integer(uw_result_type)` guard at `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:15952` and matching `uw_presence_bit < 0` guard on `mark_runtime_value_local` at line `16005` (matching `.unwrap()` in `method_calls_literals.spl`).
  - Added `test/01_unit/compiler/mir/force_unwrap_presence_int_native_spec.spl` testing `0`, `-7`, `-19`, `3`, and `42` across `d.get(k)!`, `xs.first().?!`, `if c: d.get("three")! else: 0.5`, and plain `i64?!`.
- **Verification:**
  - `test/01_unit/compiler/mir/force_unwrap_presence_int_native_spec.spl`: **1/1 PASS** (`MemoryMax=4G`, Wave 2C-8 seed).
  - `test/01_unit/compiler/mir/optional_arm_join_native_spec.spl`: **21/21 PASS** (pre-rebase control).

## Target 5: P2 Bug `workaround_annotation_spec_needs_more_than_4gb_2026-12-25`

- **Root cause of failing 5th test:**
  1. 18 bug shards under `doc/08_tracking/bug/db/*.sdn` carried mistyped header `bug_scope_selectors |bug_id, scope_id, axis, value|` instead of canonical `bug_scope_selectors |bug_id, group_id, dimension, value|`, causing `workaround_bug_snapshot(".")` to return `Err`.
  2. 5 source files carried malformed workaround comment markers (`src/compiler/80.driver/cache/stage_async_v1.spl`, `src/lib/common/archive/ustar.spl`, `src/lib/nogc_sync_mut/compression/gzip/deflate.spl`, `src/lib/nogc_sync_mut/compression/gzip/package_fixed_encoder_v1.spl`, `src/lib/nogc_sync_mut/compression/gzip/package_stored_encoder_v1.spl`).
- **Fix:**
  - Repaired all 5 workaround annotations in `d79c3f18c4db37b7c9e07099e38f87d48f7bf2df`.
  - Normalized `bug_scope_selectors` headers in all 18 shards and resealed each shard in the tracking commit.
- **Verification (under `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0`, Wave 2C-8 seed):**
  - `test/01_unit/app/bug/workaround_annotation_format_spec.spl`: **5/5 PASS** (`3:18.83` wall, Max RSS `333,444 kB`, exit 0).
  - `test/01_unit/lib/database/bug_db_shards_readonly_spec.spl`: **4/4 PASS** (`0:01.21` wall, Max RSS `132,924 kB`, exit 0).
- **Status:** `workaround_annotation_spec_needs_more_than_4gb_2026-12-25` **CLOSED** (`verification_pending -> closed`).
