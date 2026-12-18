# Seed interpreter binds `case BlockId(x)` to a foreign enum variant

Status: FIXED (P3) — 2026-12-18 (Wave-2 Lane 2)

Found 2026-12-17 (closeout1-l6-native).

The code at `src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl` did:

    fn ssa_block_id_value(block: BlockId) -> i64:
        match block:
            case BlockId(raw_id): raw_id

Under the seed interpreter, with `src/compiler/10.frontend/parser_types_expr.spl`
loaded, `BlockId(raw_id)` resolved to the unrelated enum variant
`BlockId(i64)` declared there (line 656, the gpu block-id intrinsic) instead
of the MIR `BlockId` struct. The match missed and the function returned 0
for every block. The alloca transform then re-emitted the entry allocas in
every block, and the LLVM emitter's unique-SSA guard rejected the module.

The fail-closed unwind replacement branch (`work/unwind-failclosed-20261217`,
superseding PR #17951) works around the call sites with `.id` field reads
(`block.id` in `ssa_block_id_value`, and `ssa_local_carrier_absent(local)` +
`local.id` in `ssa_local_id_value`, `ssa_local_payload_valid`, and
`var_reassign_local_id_value`), pinned by
`test/01_unit/compiler/mir_opt/ssa_id_foreign_variant_spec.spl`. The resolver
defect itself remains open: a struct-destructuring pattern must resolve against
the scrutinee's type before searching globally for variants.

Needs: a seed-run spec that declares `enum E: Foo(i64)` and `struct Foo: id: i64`
in two modules, and checks that `match Foo(id: 3): case Foo(x): x` yields 3.

---

## Resolution 2026-12-18 (Wave-2 Lane 2)

- **Root cause:** In `src/compiler_rust/compiler/src/interpreter_patterns.rs`,
  the positional class/struct branch of `Pattern::Enum` (`pattern_matches` and
  `pattern_subject_binding_paths`) checked `variant == class` and
  `classes.get(class.as_str())`. When a struct/class name like `BlockId` is
  shared across loaded modules (e.g. `mir_instruction_support.BlockId` and
  `mir_test_builder_full.BlockId`), `Value::Object` carries an owner-flattened
  identity (`__spl_flat_...__BlockId`), causing `variant == class` and
  `classes.get` to miss even with a foreign enum variant `BlockId(i64)` in scope.
- **Fix:** Added `positional_class_pattern_matches_name` using
  `crate::interpreter::class_identity_matches` and resolved `ClassDef` with
  `crate::interpreter::resolve_class_for_instance` in both `pattern_matches`
  and `pattern_subject_binding_paths`.
- **Verification (`bd915a1ce1ace6d8ee11da29ba69f7b74593bb08`, rebuilt `debug/simple` sha256 `c6ebfed1d00e2bec0740c188fd17e983db92b9bfeda9a4d5b4d4df0a11e345fc`):**
  - `cargo test --locked -p simple-compiler --lib interpreter_patterns`: 46 passed, 0 failed (`owner_flattened_struct_pattern_matches_despite_shared_class_and_foreign_enum` failed RED before fix, passed GREEN after).
  - `cargo test --locked -p simple-compiler --lib interpreter_control`: 16 passed, 0 failed.
  - `test/01_unit/compiler/interpreter/seed_struct_pattern_foreign_enum_variant_spec.spl`: failed RED (3 passed, 1 failed) on `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`, passed GREEN (4/4) in both `--mode=interpreter` and `--mode=smf` on the rebuilt binary.
  - `test/01_unit/compiler/mir_opt/ssa_id_foreign_variant_spec.spl`: 2 passed, 0 failed (`--mode=interpreter`).
  - `test/01_unit/compiler/interpreter/same_name_class_owner_identity_spec.spl`: 5 passed, 0 failed (`--mode=interpreter`).

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `fixed` (verified on Windows x86_64 against `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`, rebuilt `debug/simple.exe` `sha256:1960f3a9662dc32d05ef6ea730834582cb2d1d671f555c90d6f7259f2705d572`).
- **Windows unit test fix:** Updated `owner_flattened_struct_pattern_matches_despite_shared_class_and_foreign_enum` in `src/compiler_rust/compiler/src/interpreter_patterns.rs` to normalize `owner_a`/`owner_b` via `crate::interpreter::normalize_path_key` so backslash path normalization matches `record_flattened_owner_class`.
- `cargo test -p simple-compiler --lib interpreter_patterns`: `46 passed; 0 failed`.
- `test/01_unit/compiler/interpreter/seed_struct_pattern_foreign_enum_variant_spec.spl`: `4 total, 4 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/mir_opt/ssa_id_foreign_variant_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
