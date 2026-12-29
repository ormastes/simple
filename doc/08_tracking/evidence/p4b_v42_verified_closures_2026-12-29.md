# Fresh P4b (`0cab0412...`) & Rebuilt Rust Seed Verification & Closure Evidence — Batch V42 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Base `release/1.0.0` SHA:** `40d29d1374` (contains all 4 fix PRs below)
- **Stage 4b Compiler (`P4b`):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4-final/p4-from-p3b/bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes)
- **Scope:** Single-writer Tracking v2 closure sync (Lane G) for freshly fixed & verified bugs from Lanes A, C, E, and F, plus honest partial-progress updates for `native_spec_matcher_aggregate_equality_and_truthiness_2026-12-24` and TODO `#767`.

---

## Verified Closed Bugs (5 total: 1 already closed on `release/1.0.0`, 4 closed in this batch)

### 1. `native_field_of_untyped_object_reads_slot_zero_2026-12-23` (P1, `common`, `reviewed` — already `closed` on `origin/release/1.0.0`)
- **Fix PR:** `#22038` (`cc9f1b675851baec895a32d5a8f7fb07515d2114`, merge SHA `704eeb48db46e8c347888c0f8d7330a4ba5e6fc4`)
- **Prior Closure Record:** Already closed cleanly in `doc/08_tracking/bug/db/native_field_of_untyped_object_reads_slot_zero_2026-12-23.sdn` (`session-a-decision50-close`, `doc/08_tracking/evidence/decision50_untyped_field_slot_zero_closure_2026-12-29.md`); left untouched in this PR to avoid churn.
- **Verification Summary:**
  - `test/01_unit/compiler/mir/untyped_object_field_slot_zero_repro_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/mir/untyped_object_field_slot_zero_prevention_spec.spl`: **4/4 PASS**
  - `test/01_unit/compiler/mir/unknown_receiver_field_spec.spl`: **6/6 PASS** (incl. 2 live LLVM AOT native executions)
  - MIR verifier specs (`mir_verify_rule_registry_spec.spl` 5/5 + `mir_verify_lowering_advisory_spec.spl` 11/11): **16/16 PASS**
  - Stage 4b `P4b` native repro: annotated `val b: Box = d[0]; b.s` builds and prints `x`; untyped `d[0].s` fails closed with fatal `E-FIELD-UNKNOWN-RECEIVER`.

### 2. `python_style_format_specs_literal_on_self_hosted_2026-12-23` (P2 -> `closed`, `common`, `reviewed`)
- **Upstream PR:** `ormastes/simple-os#671` (head `359448ba610d550db4386a341c9b15283fb72363`, merge SHA `5ebf6b81b1b6930ce5109ed479938f18a13401dd`)
- **Backport PR (`release/1.0.0`):** `ormastes/simple#22064` (head `af9ce452c17bc4816ce8435b2c149f1bb6a47840`, merge SHA `d61afb0763d8204ca4eb6c22108243dc4d3b2983`)
- **Fix Summary:** Converted all 20 remaining Python-style hex format spec sites across `examples/09_embedded/simple_os/arch/arm64/gui_entry_desktop.spl`, `src/os/tools/dev/devinfo_tool.spl`, `src/os/tools/dev/lspci_tool.spl`, `src/os/tools/dev/lsusb_tool.spl`, and `src/os/userlib/device.spl` to `std.common.format.{format_hex, format_zero_pad}`; escaped the 4 hosted CSS brace sites in `src/os/hosted/hosted_browser_render_evidence.spl` and `src/os/hosted/hosted_entry.spl`; 0 residual matches across `src/os` and `ormastes/simple-os`. Satisfies and removes blockers `blk_fmtspec_frozen` and `blk_fmtspec_seed_deploy`.
- **Verification (`P4b`, `0cab0412...`):**
  - Reproducer: `test/01_unit/os/tools/dev/format_spec_os_device_reproducer_spec.spl` — **4/4 PASS**
  - Prevention: `test/01_unit/os/tools/dev/format_spec_os_zero_residual_prevention_spec.spl` — **4/4 PASS**
  - Format-spec parity: `test/fixtures/format_spec_parity/cases.spl` — **20/20 PASS** (`FORMAT SPEC PARITY groups=20 wrong=0`)
  - `check src/os/userlib/device.spl`: **OK**
  - `check-frozen-migrated-sources`: **PASS** (7 trailer-authorized, 0 violations)

### 3. `seed_interp_mkdirat_extern_missing_2026-12-23` (P2 -> `closed`, `platform_specific` [`os=linux`, `stage=seed`], `reviewed`)
- **Fix PR:** `#22067` (head `71f548d35308b42735fac43be4791662b97c0c22`, merge SHA `838b21d4924c18970c9bc32a0f872831f8be3c84`)
- **Fix Summary:** Verified Linux directory-storage POSIX externs (`mkdirat`, `fchmod`, `linkat`, `renameat`, `unlinkat`, `flock`) end-to-end through the Rust seed interpreter (`src/compiler_rust/compiler/src/interpreter_extern/posix_abi.rs`) and aligned interpreter `rt_file_lock`/`rt_file_unlock` (`src/compiler_rust/compiler/src/interpreter_extern/file_io.rs`) with the C/Rust compiled runtimes so lock files are never mutated with `pid:hostname` bytes (eliminating `local_lock_leaf_invalid`) and same-process contention fails closed.
- **Verification (rebuilt Rust seed + cargo):**
  - Reproducer: `test/01_unit/bugs/seed_interp_mkdirat_extern_repro_spec.spl` — **1/1 PASS**
  - Prevention: `test/01_unit/bugs/seed_interp_mkdirat_extern_prevention_spec.spl` — **1/1 PASS**
  - Cargo unit tests (`cargo test -j 4 -p simple-compiler --lib -- posix_abi extern_drift file_lock interpreter::expr::ops interpreter::node_exec interpreter::place array_index_by_position`): **93/93 PASS**

### 4. `seed_interp_widened_u8_shift_is_unsigned_2026-12-23` (P2 -> `closed`, `common`, `reviewed`)
- **Fix PR:** `#22067` (head `71f548d35308b42735fac43be4791662b97c0c22`, merge SHA `838b21d4924c18970c9bc32a0f872831f8be3c84`)
- **Fix Summary:** Widened `u8 << n` and `u16 << n` to signed `Value::Int(i64)` in `src/compiler_rust/compiler/src/interpreter/expr/ops.rs`, removed the `LAST_SHIFT_WIDENED` workaround, and tightened `uint_arith_wrap_width` so narrow unsigned wrapping only absorbs fitting untyped integer literals rather than re-narrowing widened shifts or `i64` values.
- **Verification (rebuilt Rust seed + cargo):**
  - Reproducer: `test/01_unit/bugs/seed_interp_widened_u8_shift_repro_spec.spl` — **2/2 PASS**
  - Prevention: `test/01_unit/bugs/seed_interp_widened_u8_shift_prevention_spec.spl` — **2/2 PASS**
  - Unsigned regression specs (`u8_times_wider_int_widens_spec.spl` 2/2, `jit_narrow_unsigned_wrap_spec.spl` 4/4, `u32_wrap_arith_spec.spl` 15/15): **21/21 PASS**
  - Cargo unit tests: **93/93 PASS**

### 5. `seed_interpreter_takes_bool_as_array_index_2026-12-24` (P2 -> `closed`, `common`, `reviewed`)
- **Fix PR:** `#22067` (head `71f548d35308b42735fac43be4791662b97c0c22`, merge SHA `838b21d4924c18970c9bc32a0f872831f8be3c84`)
- **Fix Summary:** Added `write_index_value`, `counted_store_index`, and `validate_place_index_types` across `node_exec.rs`, `place.rs`, and `interpreter_helpers/args.rs` so array, byte-array, fixed-size-array, tuple, and compound place stores reject `bool`, float, `text`, struct, enum, and `nil` indices with `must be an integer` and never wrap `u64` underflow into negative count-from-end indices.
- **Verification (rebuilt Rust seed + cargo):**
  - Reproducer: `test/01_unit/bugs/seed_interp_bool_array_index_repro_spec.spl` — **2/2 PASS** (including all 4 `refused_*.spl` fixtures)
  - Prevention: `test/01_unit/bugs/seed_interp_bool_array_index_prevention_spec.spl` — **3/3 PASS**
  - Cargo unit tests: **93/93 PASS**

---

## Honest Progress Updates (Kept Open / `verification_pending`)

### 6. `native_spec_matcher_aggregate_equality_and_truthiness_2026-12-24` (P2 — KEPT `open`)
- **Partial Fix PR:** `#22041` (head `f90125af4e3154a40af07149bb166837724458a6`, merge SHA `7f039d0c00b0d52ef906b267a31a1639bd162582`)
- **Fixed Library Half (`src/lib/nogc_sync_mut/spec.spl`):**
  - Dict structural equality (cases 4–5) and empty-value truthiness parity (`""`, `[]`, `{}`, `None`; cases 7–9) fixed in `src/lib/nogc_sync_mut/spec.spl`.
  - Native must-pass / must-fail parity repro (`SIMPLE_DIRECT_FAST_PATH=0`): **26/26 exact outcomes** (16/16 must-pass ok, 10/10 must-fail FAILED with exact messages).
  - `test/01_unit/lib/spec/spec_native_dict_eq_and_empty_truthiness_spec.spl`: **4/4 PASS** (interpreter and native AOT).
  - `test/01_unit/lib/spec/any_matcher_must_fail_spec.spl`: **4/4 PASS** (59/59 must-fail + 43/43 must-pass).
  - `test/01_unit/lib/spec/spec_assert_none_nil_and_dict_truthiness_prevention_spec.spl`: **4/4 PASS**.
- **Remaining Open Compiler Half:** Erased `struct` and `tuple` values passed to `any`/untyped parameters still arrive as unregistered raw addresses in native code (cases 1–3 and 6); compiler call-site boxing/registration remains open.

### 7. TODO `#767` (`(coff-spec) Execute COFF weak fallback acceptance cases on admitted FullCLI` — KEPT `verification_pending`)
- **Fix & Verification PR:** `#22041` (merge SHA `7f039d0c00b0d52ef906b267a31a1639bd162582`)
- **Verified Linux `x86_64` Stage-4b `P4b` (`0cab0412...`) Receipt:**
  - Removed stray `@when(os = "windows" or feature = "coff")` guard from `coff_collect_directives` in `src/compiler/70.backend/linker/coff/coff_directives.spl`.
  - `test/01_unit/compiler/backend/linker/coff_link_spec.spl` (`P4b --mode=interpreter`, without `SIMPLE_FEATURES=coff`): **48/48 PASS**.
  - `test/01_unit/compiler/backend/linker/coff_directives_spec.spl`: **8/8 PASS**.
- **Why Kept `verification_pending`:** Criterion `crit_767_coff_link_spec_stage4` (`route_ref=stage4_full_cli_coff`, `policy=all_required_routes`) requires executing `coff_link_spec.spl --assert-ran` on an admitted Stage-4 FullCLI binary (and Windows FullCLI per `2026-12-26 win-v1d`), whereas `P4b` (`0cab0412...`) is the Linux `core-host-slim` CLI and producer TODO `#763` remains open. Appended passing Linux Stage-4b receipt `rcpt_p4b_v42_767_linux_20261229` and preserved honest `verification_pending` status.
