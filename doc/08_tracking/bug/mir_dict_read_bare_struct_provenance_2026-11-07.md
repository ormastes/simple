# MIR dict-read struct value provenance registered the bare struct name

- **ID:** mir_dict_read_bare_struct_provenance_2026-11-07
- **Severity:** P1 (blocks Stage 2 `compiler_cli_build`)
- **Status:** fix-implemented-verification-pending
- **Found by:** sanctioned bootstrap run 13 (`5fdf9fa`), shards 2-7 of `compiler_cli_build`

## Symptom

116 MIR lowering errors in two files:

- `src/os/smf/smf_dynlib.spl` (80): `ambiguous struct/class field owner
  'DynSmfLoadedLibrary': no module-qualified type provenance` and
  `field '<f>' on ambiguous struct/class owner 'DynSmfLoadedLibrary': no exact layout`
- `src/compiler/99.loader/loader/module_loader.spl` (36): the same for `LoadedModule`.

Every site reads a struct out of a `Dict<K, OwnStruct>` (`val loaded =
DYNSMF_LIBRARIES[h]`, `val module = self.modules[path]`) and then reads a field.

## Not a duplicate definition

The same-named structs are distinct live types, not merge duplicates:
`os.smf.smf_dynlib.DynSmfLoadedLibrary` (module-private struct, mapping
receipts) vs `os.smf.dynsmf_session.DynSmfLoadedLibrary` (exported class,
session view); `compiler.loader.module_loader.LoadedModule` (`reader:
SmfReaderImpl`) vs `module_loader_compat.LoadedModule` (`reader: text`,
`exec_mappings`). Each has its own consumers. The source is correct.

## Root cause

`mir_struct_symbol_name` (`src/compiler/50.mir/_MirLowering/module_lowering.spl`)
returned the BARE struct name for value provenance (dict reads, module-global
struct reads, `Dict.keys()/values()` element tags). The dict value type is a
canonical MIR id (>= 1000000000) that is not in the HIR symbol table, so the
canonical inverse was taken and stripped to its last segment. Because another
module declares a same-named struct with a different field list, the bare
name is conflict-warned and `resolve_field_index` / `resolve_base_struct_name`
fail closed.

## Fix

Value provenance prefers the module-qualified declaration layout key: the
symbol-table path uses `struct_value_provenance_key`, and the canonical path
folds `<module>::<Name>` through `declared_struct_layout_key`. The bare name
is kept only when no unambiguous qualified layout is registered. The for-in
element owner published from a declared `[Record]`/`Dict.values()` element
type (`src/compiler/50.mir/mir_lowering_stmts.spl`, for-in setup) had the same
bare-name defect and now uses `struct_value_provenance_key` for structs.

Spec: `test/01_unit/compiler/50.mir/dict_read_struct_owner_provenance_spec.spl`
(before the fix 1/8 examples pass -- only the uncontested control -- after 8/8, seed-hosted in-process harness; including a negative case: a field only the OTHER
same-named struct declares is rejected against the exact layout).

## Verification pending

The run-13 Stage 2 binary embeds the unfixed compiler, so it cannot verify
the source fix; the next bootstrap Stage 2 build closes this row.

## Verification Update (2026-12-07, Batch A1-V2, Linux ARM64)

- `test/01_unit/compiler/50.mir/dict_read_struct_owner_provenance_spec.spl` (seed `--mode=interpreter`): 8/8 PASS.
- Pending (`waiting_verify`): Stage-2/Stage-3 `compiler_cli_build` covering `src/os/smf/smf_dynlib.spl` and `src/compiler/99.loader/loader/module_loader.spl` with 0 ambiguous struct/class field owner errors.

## Verification Update (2026-12-17, Carbon P1-B, Linux ARM64, verification_pending)

Verified at `1b2a8358d5b1af9cfb5c8f779d744de83a12e4c7` on `linux_aarch64`:
- `test/01_unit/compiler/50.mir/dict_read_struct_owner_provenance_spec.spl`: `8 total, 8 passed, 0 failed` (`simple-seed-tip test --no-session-daemon`).
- `test/01_unit/compiler/50.mir/dict_read_struct_owner_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`simple-seed-tip test --no-session-daemon`).
- Stage-2 native ARM64 LLVM (`390e313ca455844753b126e2281b4995a2b413b132b05ceae812e8fafe2b97f1`) and Cranelift (`03b585265739cb329873c586d47a5a74838a627aaaded4c95006ede98353384a`) ELFs for `test/fixtures/compiler/dict_read_struct_owner_provenance/main.spl` compiled/linked/executed (`dict-read-struct-owner-provenance-ok`, `exit=0`).
- Status remains `verification_pending`: `waiting_verify` still requires full Stage-3 `compiler_cli_build` covering `smf_dynlib.spl` and `module_loader.spl` with 0 ambiguous struct/class field owner errors (Stage-3 `p3-from-s2` still running in a separate lane).

## Verification Update (2026-12-17, `carb3-L1`, `linux_aarch64`, `verification_pending`)

- **Code SHA:** `b45c6ba7d06`
- `SEED` (`7822808ad2d75b96`): `dict_read_struct_owner_provenance_spec.spl` `8/8 PASS`, `dict_read_struct_owner_prevention_spec.spl` `3/3 PASS`.
- `STAGE2` (`519d0a7279b1`, pin `805680411c35`) `native-build --source test`: `test/fixtures/compiler/dict_read_struct_owner_provenance/main.spl` (`dict-read-struct-owner-provenance-ok`, `rc=0`).
- **Status:** remains `verification_pending` (`blk_stage3_compiler_cli`: full Stage-3 `compiler_cli_build` covering `smf_dynlib.spl` and `module_loader.spl` with 0 ambiguous struct/class field owner errors pending).

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/compiler/50.mir/dict_read_struct_owner_prevention_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `242.54s`).
- `test/01_unit/compiler/50.mir/dict_read_struct_owner_provenance_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `242.87s`).
- **Reason kept `verification_pending`:** Both specs timed out on Stage-4 Windows `simple.exe run`, and closure requires full Stage-3 `compiler_cli_build` covering `smf_dynlib.spl` and `module_loader.spl`.
