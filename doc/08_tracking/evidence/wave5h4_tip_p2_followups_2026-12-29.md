# Wave 5H-4: Stale-Spec Drift Repairs and Rust Seed LLVM P2 Verification Closure (2026-12-29)

- **Branch:** `work/close-tip-p2-followups-wave5h4-20261229`
- **Base HEAD (`origin/release/1.0.0`):** `a5f60550ee157a882639c67206cd74e316674857`
- **Host:** `linux-x86_64` (LLVM 23.1.9 at `/usr/lib/llvm-23`)
- **Stage Ruling (`0768fb0f94`, `a8f7162d35`):**
  - `TIP_BIN` (`/home/yoon/dev/wt-tip-stage1-file-obj/build/bootstrap/stage1/simple`, source `de200d5e0bd1efb3d1fc730e710e35bc090655a4`, sha256 `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`, no `stage2-provenance.receipt`) is **`stage=stage1`**, NOT `stage=stage2`, and does NOT clear `stage=stage2` selectors or rebuilt Stage-2/Stage-3a self-hosted compiler blockers.
  - Default Rust seed (`SEED`, `stage=seed`, Cranelift-only): sha256 `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`.
  - Temporary LLVM 23.1.9 Rust seed (`--features llvm`, built from this tree for verification and deleted with `src/compiler_rust/target/` afterwards): sha256 `af15bb657b2cecf8618d12708d4920980ce9877af3325537c6a38273ea681793`.
- **Safety wrapper:** Simple runs/tests ran sequentially under `systemd-run --user --scope -p MemoryMax=5G -p TasksMax=256`; Cargo builds/tests ran under `systemd-run --user --scope -p MemoryMax=10G env CARGO_BUILD_JOBS=2`, and `src/compiler_rust/target/` was cleaned immediately afterwards.

## Summary Table

| # | Group | Bug ID | Verdict | Summary |
|---|---|---|---|---|
| 1 | A | `interp_range_bound_accessor_stops_2026-12-24` | **UNMODIFIED** (`verification_pending`) | Kept untouched per `0768fb0f94`/`a8f7162d35`; Wave 5H-2 already logged `stage1` `TIP_BIN` PASS and held it for genuine `stage2`. |
| 2 | A | `native_equality_with_untyped_mixed_literal_2026-12-24` | **UNMODIFIED** (`verification_pending`) | Kept untouched per `0768fb0f94`/`a8f7162d35`; Wave 5H-2 already logged `stage1` `TIP_BIN` PASS and held it for genuine `stage2`. |
| 3 | A | `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24` | **UNMODIFIED** (`verification_pending`) | Kept untouched per `0768fb0f94`/`a8f7162d35`; Wave 5H-2 already logged `stage1` `TIP_BIN` PASS and held it for genuine `stage2`. |
| 4 | A | `selfhosted_unparsable_hole_in_text_kept_without_message_2026-12-26` | **UNMODIFIED** (`verification_pending`) | Kept untouched per `0768fb0f94`/`a8f7162d35`; Wave 5H-2 already logged `stage1` `TIP_BIN` PASS and held it for genuine `stage2`. |
| 5 | B | `text_accum_release_walk_grows_cfg_2026-12-24` | **HELD** (`verification_pending`) | Repaired stale 5-arg `tar_site_reachable` calls, wildcard import visibility, and Decision 50 boot-path alignment in `text_accum_release_spec.spl` (15/15 PASS) and added `text_accum_release_cfg_invariance_prevention_spec.spl` (2/2 PASS); logged `stage1` `TIP_BIN` native CFG invariance PASS (`ok=true max_len=1 bad_edge=0 l2000=1 l2001=0`, RC=0). Held honestly on `blk_native_tar_cfg_verify` awaiting a genuine post-P4 Stage-2 binary. |
| 6 | B | `parser_nested_block_do_import_typed_var_gaps_2026_11_07` | **HELD** (`verification_pending`) | Repaired stale `tag=45 EXPR_ATOM` fixture in `flat_expr_unsupported_loud_spec.spl` to genuinely unsupported `EXPR_BREAK` (`tag=20`, `val x = break`); all 5 frontend specs PASS on fresh seed (4/4, 9/9, 22/22, 6/6, 6/6); logged `stage1` `TIP_BIN` PASS across all 4 parser shapes (`do=42`, `nested=42`, no-init dynamic array `E0002`, import alias `new` `E0002`, unaliased import `new` `E0002`). Held honestly on `blk_selfhost_do_bridge` awaiting a genuine Stage-2 binary. |
| 7 | C | `seed_llvm_compares_unsigned_integers_signed_2026-12-24` | **CLOSED** | Verified fixed in commit `224caf065e38b3dde48c8a7846b7609c74d8b7c9` (`instructions.rs:387-399` emits `IntPredicate::ULT/ULE/UGT/UGE` + `fix_mixed_sign`). Added Rust LLVM IR unit tests (`10/10 PASS`) and native AOT integration test `llvm_unsigned_cmp_native.rs` (`2/2 PASS`). Verified real LLVM 23.1.9 native compilation and execution via `seed_llvm_unsigned_cmp_repro_spec.spl` (`2/2 PASS`, `0 skipped`) and `seed_llvm_unsigned_cmp_prevention_spec.spl` (`2/2 PASS`, `0 skipped`). Dry-run: `allowed_common_global` (`RC=0`). |

## Detailed Verification Log

### Group B: Stale-Spec Drift Repairs (Held `verification_pending` for Genuine Stage-2)

#### 5. `text_accum_release_walk_grows_cfg_2026-12-24` — HELD (`verification_pending`)
- **Spec repairs:**
  - Updated 6 stale 5-arg `tar_site_reachable(...)` calls in `test/01_unit/compiler/mir/text_accum_release_spec.spl` to the current 6-arg signature passing `no_resets: [TarSite]`, switched module import to wildcard so module-level `TAR_CONCAT_FN` initializer resolves cleanly, and aligned the `struct Holder` field-accumulator example to `expect_kept_on([""], field, "f")` matching the existing class-method example under Decision 50 `E-FIELD-UNKNOWN-RECEIVER`.
  - Added distinct prevention spec `test/01_unit/compiler/mir/text_accum_release_cfg_invariance_prevention_spec.spl`.
- **Fresh Seed Specs (`bb5668539aaa`):**
  - `test/01_unit/compiler/mir/text_accum_release_spec.spl`: `15 total, 15 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/text_accum_release_cfg_invariance_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Stage-1 `TIP_BIN` Native Probe (`9ef49f3a`):**
  - Verbatim 6-arg `tar_site_reachable` 1000-block backward/forward/cyclic/unreachable CFG invariance probe compiled with `TIP_BIN native-build --backend llvm`: `BUILD_RC=0`, stdout `ok=true max_len=1 bad_edge=0 l2000=1 l2001=0`, `RUN_RC=0`.
- **Hold reason:** `blk_native_tar_cfg_verify` remains active per `0768fb0f94`/`a8f7162d35` until verified on a genuine Stage-2 binary with `stage2-provenance.receipt`.

#### 6. `parser_nested_block_do_import_typed_var_gaps_2026_11_07` — HELD (`verification_pending`)
- **Spec repair:**
  - Updated stale `tag=45 EXPR_ATOM` fixture in `test/01_unit/compiler/frontend/flat_bridge_coverage/flat_expr_unsupported_loud_spec.spl` (since `EXPR_ATOM` is now supported at `convert_nodes.spl:1123`) to genuinely unsupported `EXPR_BREAK` (`tag=20`, parsed from real source `val x = break`).
- **Fresh Seed Specs (`bb5668539aaa`):**
  - `test/01_unit/compiler/frontend/flat_bridge_coverage/flat_expr_unsupported_loud_spec.spl`: `4 total, 4 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/frontend/flat_ast_do_block_bridge_spec.spl`: `9 total, 9 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/frontend/parser_contextual_new_scope_spec.spl`: `22 total, 22 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/parser/import_alias_new_refused_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/parser/dynamic_array_without_value_message_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`).
- **Stage-1 `TIP_BIN` Live Probes (`9ef49f3a`, all 4 parser shapes):**
  - `do:` block (`b6_do.spl`): `TIP_BIN run` -> `do=42` (`RC=0`); `TIP_BIN native-build --backend llvm` -> `do=42` (`BUILD_RC=0`, `BIN_RC=0`).
  - Nested block + typed `var new: [i64; 2]` (`b6_nested_typed.spl`): `TIP_BIN run` -> `nested=42` (`RC=0`); `TIP_BIN native-build --backend llvm` -> `nested=42` (`BUILD_RC=0`, `BIN_RC=0`).
  - `var new: [i64]` without initializer (`b6_noinit_arr.spl`): `TIP_BIN check` refuses with `error[E0002]: a dynamic array needs an initial value: write '= []' for an empty array` (`RC=1`).
  - `use provider.{items as new}` (`b6_import_alias_new.spl`): `TIP_BIN check` refuses with `error[E0002]: an import cannot be renamed to 'new'; choose another alias` (`RC=1`).
  - `use provider.{new}` (`b6_import_unaliased_new.spl`): `TIP_BIN check` refuses with `error[E0002]: an import cannot bind 'new'; rename it with 'as <alias>'` (`RC=1`).
- **Hold reason:** `blk_selfhost_do_bridge` remains active per `0768fb0f94`/`a8f7162d35` until the do-block bridge and import-new refusal specs run on a genuine Stage-2 binary with `stage2-provenance.receipt`.

### Group C: Already-Fixed Rust Seed LLVM Backend P2 Closure

#### 7. `seed_llvm_compares_unsigned_integers_signed_2026-12-24` — CLOSED
- **Source verification:** Commit `224caf065e38b3dde48c8a7846b7609c74d8b7c9` (ancestor of HEAD) fixed unsigned ordering, division, and remainder in `src/compiler_rust/compiler/src/codegen/llvm/instructions.rs:213-234,387-399`: `either_unsigned` checks `U8 | U16 | U32 | U64` on either operand, emits `IntPredicate::ULT / ULE / UGT / UGE` (`ucmp`), and calls `fix_mixed_sign(unsigned)?` for mixed signed/unsigned comparisons.
- **Rust LLVM Unit & Native Integration Tests (`--features llvm`, LLVM 23.1.9, `MemoryMax=10G`, `CARGO_BUILD_JOBS=2`):**
  - Added `unsigned_ordering_compares_use_unsigned_icmp` (asserts `icmp ult/ule/ugt/uge` across `U8`/`U16`/`U32`/`U64` with zero `slt/sle/sgt/sge`) and `mixed_sign_ordering_compares_guard_negative_signed` (`select i1 %neg` across `<`, `<=`, `>`, `>=`, `==`, `!=`) in `src/compiler_rust/compiler/src/codegen/llvm/instructions.rs`.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib --features llvm -- codegen::llvm::instructions::tests`: **`10 passed; 0 failed`**.
  - Added `src/compiler_rust/compiler/tests/llvm_unsigned_cmp_native.rs` compiling and executing `test/fixtures/compiler/unsigned_operations/main.spl` and high-bit `u64`/`u32`/`u16`/`u8`/mixed-sign probes through `NativeProjectBuilder` with `backend: "llvm"`.
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --features llvm --test llvm_unsigned_cmp_native`: **`2 passed; 0 failed`**.
- **Real LLVM 23.1.9 Rust Seed Reproducer & Prevention Specs (`sha256=af15bb657b2cecf8618d12708d4920980ce9877af3325537c6a38273ea681793`):**
  - `test/01_unit/bugs/seed_llvm_unsigned_cmp_repro_spec.spl`: **`2 total, 2 passed, 0 failed, 0 skipped`** (`RC=0`, real Cranelift + real LLVM native compilation and execution of `u64 >= 2^63` vs `0`, `while i < bound`, `u32`/`u16`/`u8`, mixed signed/unsigned).
  - `test/01_unit/bugs/seed_llvm_unsigned_cmp_prevention_spec.spl`: **`2 total, 2 passed, 0 failed, 0 skipped`** (`RC=0`, byte-for-byte parity across interpreter, Cranelift, and real LLVM native execution on `test/fixtures/compiler/unsigned_operations/main.spl`).
  - `src/compiler_rust/target/` removed after verification.
- **Canonical Dry-Run:** `tracking_policy_v2 --dry-run` on `seed_llvm_compares_unsigned_integers_signed_2026-12-24` -> `allowed_common_global` (`RC=0`).
