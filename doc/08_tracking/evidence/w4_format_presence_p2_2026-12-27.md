# Lane W4-FORMAT-PRESENCE-P2 Audit, Fix, and Verification Receipt (2026-12-27)

- **Branch / Base:** `work/rel100-w4-format-presence-p2-20261227` from `origin/release/1.0.0` (`8b82428013`)
- **Host:** Linux (`linux_x86_64`)
- **Binaries used:**
  - Rust seed: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple` (pre-fix binary for interpreter specs + pre-fix JIT reproducer)
  - Stage-2 debug binary: `/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug` (with `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`)
  - Post-fix Rust seed JIT verification: `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler` (Cranelift JIT against modified `simple-compiler` sources)

---

## 1. `python_style_format_specs_literal_on_self_hosted_2026-12-23`

- **Canonical shard:** `doc/08_tracking/bug/db/python_style_format_specs_literal_on_self_hosted_2026-12-23.sdn`
- **Primary file:** `src/lib/common/format.spl`
- **Recommended disposition:** **`STAYS BLOCKED`**

### Audit Findings
1. **Non-frozen `simple` tree is clean:**
   - All 174 non-frozen `src/` sites, 79 `src/compiler_rust/lib/std` sites, and 25 `test/` sites remain converted to `std.common.format`.
   - Repository-wide regex audit of `*.spl` outside `src/os` and `examples/09_embedded/simple_os` found **0** remaining unconverted Python-style format specs (only intentional literal-preservation test fixtures such as `test/01_unit/bugs/f64_contains_and_format_probe.spl`, `test/fixtures/compiler/result_interp/report.spl:78`, and doc/spec comments).
   - The Rust seed parser already keeps Python-style specs literal with `W-STR-BRACE-001`, and unreachable `ExprWithFormat` code was already removed (`5028420776`).
2. **Recorded blockers remain genuinely active upstream:**
   - `src/os` (`simple-os`) and `examples/09_embedded/simple_os` (`simple-os-examples`) are `phase1_frozen` in `config/check/frozen_migrated_sources.sdn` (`destination_repo = https://github.com/ormastes/simple-os`).
   - Direct inspection of `ormastes/simple-os` (`main`) confirms the unconverted sites are still present upstream:
     - `tools/dev/lspci_tool.spl`: lines 17, 24, 31 (`{bus:02x}`, `{device:02x}`, `{vendor:04x}`, `{dev_id:04x}`, `{class_code:02x}`, `{subclass:02x}`, `{prog_if:02x}`)
     - `tools/dev/lsusb_tool.spl`: lines 24, 75 (`{bus:02x}`, `{device:02x}`, `{vendor:04x}`, `{dev_id:04x}`, `{port:02x}`, `{vid:04x}`, `{pid:04x}`, `{cls:02x}`)
     - `tools/dev/devinfo_tool.spl`: line 38 (`{vendor:04x}`, `{dev_id:04x}`)
     - `userlib/device.spl`: line 93 (`{class_code:#x}`)
   - Per standalone-product ownership rules, frozen legacy copies under `src/os` and `examples/09_embedded/simple_os` are not edited here without an upstream fix in `ormastes/simple-os` and `Allow-Frozen-Legacy-Update`.
   - Both blockers (`blk_fmtspec_frozen` and `blk_fmtspec_seed_deploy`) remain open.

### Passing Verification Evidence (`>= 2` distinct existing `_spec.spl` files)
- `test/01_unit/lib/common/format_spec.spl`: **45/45 passed** (`--mode=interpreter --no-db`)
- `test/01_unit/bugs/f64_contains_and_format_spec_spec.spl`: **14/14 passed** (`--mode=interpreter --no-db`)
- `test/01_unit/compiler/frontend/interp_debug_format_spec.spl`: **3/3 passed** (`--mode=interpreter --no-db`)
- Probe `test/01_unit/bugs/f64_contains_and_format_probe.spl`: **31/31 ok** on Stage-2 (`simple-debug`) and **31/31 ok** on seed JIT (with `W-STR-BRACE-001` diagnostics as designed)

---

## 2. `presence_value_in_string_wrong_on_stage2_interpreter_and_seed_2026-12-23`

- **Canonical shard:** `doc/08_tracking/bug/db/presence_value_in_string_wrong_on_stage2_interpreter_and_seed_2026-12-23.sdn`
- **Primary files:**
  - Stage-2 interpreter (already fixed in `43b18da33fc`): `src/compiler/70.backend/backend/interpreter_optional.spl`, `src/compiler/70.backend/backend/interpreter_places.spl`
  - Rust seed JIT (fixed in this PR): `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`, `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`
- **Recommended disposition:** **`MOVE TO VP`** (both halves are now implemented and verified — Stage-2 live on rebuilt `simple-debug`, Rust seed JIT verified via `cargo test -p simple-compiler`; moves to `verification_pending` until a rebuilt Rust seed binary runs `SIMPLE_EXECUTION_MODE=jit <rebuilt-seed> run test/fixtures/compiler/presence_value/report_text.spl` to record a green `crit_seed_jit` receipt superseding `rcpt_r2a_presence_20261224`)

### Audit Findings
1. **Stage-2 interpreter half (verified GREEN on rebuilt Stage-2 binary):**
   - `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 SIMPLE_LIB=src /home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug run test/fixtures/compiler/presence_value/report_text.spl` outputs:
     ```text
     PRESENT 5
     ABSENT nil
     TEXT nil
     ```
2. **Rust seed JIT half (pre-fix RED -> post-fix GREEN):**
   - Pre-fix live run (`SIMPLE_EXECUTION_MODE=jit` on pre-fix seed binary) on `test/fixtures/compiler/presence_value/report_text.spl` printed:
     ```text
     PRESENT Option::Some(5)
     ABSENT Option::None
     TEXT nil
     ```
   - Extended pre-fix probe also exposed three related faults in `lower_exists_check`:
     - `i64?` / `f64?` / `bool?` (and bound `val v = a.?`): `MirLowerer::first_value_is_plain` walked into `LetIn { body: If { then_branch: rt_unwrap_or_self, else_branch: Nil } }` and returned `Some(false)` because `then_branch.ty` was `Pointer<T>` (not a raw scalar), so `optional_scalar_renderer` picked `rt_opt_value_to_string` / `rt_opt_f64_value_to_string` (`Option::Some(...)` / `Option::None`) instead of `rt_to_string`.
     - `Option<i64>` / `Option<f64>` / `Option<bool>` / `Option<text>`: `lower_exists_check` set `payload_ty` to the bare inner type (`I64`, `F64`, `BOOL`, `STRING`). Raw scalar slots reinterpreted absent `RT_NIL` (`3`) as `3` / `1.5e-323`, while bare `TypeId::STRING` skipped `rt_value_to_string` in `lower_fstring` and passed `RT_NIL` directly to `rt_string_concat` (empty line).
     - `Result<T, E>` and explicit `Some(f64)`: `rt_unwrap_or_self` only unwraps `OPTION_ENUM_ID` (leaving `Result` wrapped so `Ok(9).?` printed a shifted pointer `4887948991521`), and for explicit `Some(f64)` it returned raw IEEE-754 bits instead of a tagged float.

### Exact Fixes Applied
1. `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`:
   - Added `MirLowerer::is_exists_check_body(local_idx, body)` matching the `lower_exists_check` `If { condition: rt_is_present(Local(local_idx)), else_branch: Nil }` shape, and returned `Some(true)` from `first_value_is_plain` for `HirExprKind::LetIn` with that body. This routes `{x.?}`, `print x.?`, and `val v = x.?; "{v}"` through `rt_to_string` (payload or `nil`) while keeping non-`.?` `{opt}` formatting unchanged.
2. `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` (`lower_exists_check`):
   - Wrapped raw scalar and `text` payload types from `result_like_payload_type` via `self.module.types.register_optional(ty)` so `Option<T>.?` and `Result<T, E>.?` preserve tagged `nil` on the absent arm and pass through `rt_value_to_string`.
   - Selected `"rt_enum_payload"` for `Result` subjects and `"rt_option_float_tagged"` for float optional subjects (`f64?`, `f32?`, `Option<f64>`, `Option<f32>`), keeping `"rt_unwrap_or_self"` for all other subjects.
3. `src/compiler_rust/compiler/tests/exists_check_string_interpolation_jit.rs`:
   - Added Cranelift JIT integration tests covering `report_text.spl` shapes plus `i64?`, `Option<i64>`, `f64?`, `Option<f64>`, `Some(0.1)`, `bool?`, `Option<bool>`, `Option<text>`, `Result<i64, text>`, `Result<text, text>`, bound `val v = a.?`, condition/bool-return/`== true/false` parity, and unchanged `{sa}/{sb}` without `.?`.

### Passing Verification Evidence (`>= 2` distinct existing `_spec.spl` files + Rust JIT tests)
- Existing `.spl` specs (`--mode=interpreter --no-db`):
  - `test/01_unit/compiler/70.backend/interpreter_presence_interpolation_repro_spec.spl`: **3/3 passed**
  - `test/01_unit/compiler/70.backend/interpreter_presence_interpolation_prevention_spec.spl`: **3/3 passed**
  - `test/01_unit/compiler/50.mir/presence_word_consumers_spec.spl`: **18/18 passed**
  - `test/01_unit/compiler/50.mir/dotq_bool_slot_presence_spec.spl`: **7/7 passed**
- Stage-2 binary live run (`simple-debug` on `test/fixtures/compiler/presence_value/report_text.spl`): **PASS** (`PRESENT 5` / `ABSENT nil` / `TEXT nil`)
- Seed interpreter live run (`SIMPLE_EXECUTION_MODE=interpreter` on `test/fixtures/compiler/presence_value/report_text.spl`): **PASS** (`PRESENT 5` / `ABSENT nil` / `TEXT nil`)
- Rust seed Cranelift JIT & interpreter tests (`cargo test -p simple-compiler`):
  - `exists_check_string_interpolation_jit`: **2/2 passed**
  - `exists_check_bool_compare_jit`: **3/3 passed**
  - `array_accessor_places_jit`: **32/32 passed**
  - `dotq_struct_field_presence_interp`: **5/5 passed**
  - `simple-compiler --lib -- exists`: **44/44 passed**
  - `simple-compiler --lib -- optional`: **81/81 passed**
