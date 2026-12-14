# native-build with an absolute entry under `/test/` collects zero source files (2026-11-12)

Status: closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64

## Symptom
Stage 2 (aarch64) `native-build <abs>/test/.../x.spl` fails at `phase=load_sources`:
`compiler entry '<abs>' collected zero source files: the entry must be a path to a .spl file ...`.
The same file given RELATIVE to the cwd builds and runs.

## Matrix (binary pinned-f8ad54b28467 stage2, cwd = pinned dir, hello-world, SIMPLE_BOOTSTRAP=1)
| entry | result |
|---|---|
| `zzh.spl` (repo root, relative) | OK |
| `test/zz_abs/zzh.spl` (relative) | OK |
| `src/zz_abs/zzh.spl` (relative) | OK |
| `<abs>/zzh.spl` (repo root) | OK |
| `<abs>/test/zz_abs/zzh.spl` | **FAIL zero sources** |
| `<abs>/src/zz_abs/zzh.spl` | OK |
| `<scratch outside repo>/h.spl` | OK |

So it is not "absolute paths in the source root" but any path whose text contains `/test/`
(also `/tests/`, `/testdata/`, `/verification/`, and `/doc/` outside `src/`). A relative
`test/x.spl` has no leading `/` and slips past the substring check, which is why the relative
spelling "works". (A relative `sub/test/x.spl` would fail too.) Scratch dirs that happen to be
outside any `test/` dir pass, matching the second observer.

## Root cause
`SIMPLE_COMPILER_TRACE=1` shows no `[collect_sources]` and no `[explicit-source]` line, i.e. the
entry went through the import-closure collector, not the explicit one:

- `src/compiler/80.driver/driver_source_pipeline_loading.spl:917-923`: for the entry input,
  `if explicit_entry_closure or native_group_inputs.len() > 0: _driver_collect_explicit_compiler_source`
  `else: _driver_collect_entry_import_source`. `explicit_entry_closure` (line 356) is true only when
  `compiler_source_entry` config is set; here the entry arrived via `SIMPLE_NATIVE_BUILD_ENTRY`
  (line 329-334), so the else branch runs.
- `src/compiler/80.driver/driver_entry_closure_core.spl:1956` (`_driver_collect_entry_import_source_untimed`):
  `normalized.contains("/test/") or ... "/tests/" ... "/testdata/" ... is_repository_doc ... "/verification/"`
  returns `[]`. That production-closure packaging filter is meant for imported modules, but is applied to
  the requested entry itself. Result is empty -> line ~1002 error in the pipeline file.

## Fix options
1. (1 line, preferred) at `driver_source_pipeline_loading.spl:920` also use the explicit collector when
   the entry came from `SIMPLE_NATIVE_BUILD_ENTRY`: `if explicit_entry_closure or native_group_inputs.len() > 0 or native_entry_env != "":`.
   The explicit collector (driver_entry_closure_core.spl:1882) has no packaging filters, matching the
   neighbouring comment ("Applying those filters to the explicit entry makes a real, existing file disappear").
2. Make `_driver_collect_entry_import_source` skip the filter for the root entry.
Not implemented here: the only test surface is the pipeline method (needs a full stage2 redeploy to
observe), so no honest red/green spec on the seed was possible; verify by re-running the matrix row above.

## Fix (2026-11-12)
Second observer: the Windows Stage 2 parse-shard children. They rebase the
entry onto the frozen SCV snapshot (`<checkout>/build/scv/snapshots/<rev>/test/...`),
an absolute spelling that contains `/test/`, so every `test/` fixture entry
(the Phase 4 Hello gate `test/01_unit/app/provider_cli/fixtures/provider_hello.spl`)
collected zero sources in both children. With a HIR worker admitted the
build then failed (`HIR worker requires an explicit frozen entry closure`),
so the outcome depended on free host memory.

`driver_source_pipeline_loading.spl` now loads the requested entry with
`_driver_collect_requested_entry_source` (driver_entry_closure_core.spl):
same alias policy (`_driver_entry_closure_mode()`) as the closure walk, no
test/doc filter. Imported modules keep the filter.
Spec: `test/01_unit/compiler/driver/requested_entry_test_tree_spec.spl` (1/1).
`driver_source_loading_spec` is 5/10 both with and without this change.


## Addendum 2026-11-27 (lane work/w2-1-compiler-hir-mir-20261127)

- Verified host unit spec `test/01_unit/compiler/driver/requested_entry_test_tree_spec.spl` (`1/1` passed, `0` failed in `--mode=interpreter`).
- Aligned `.sdn` shard status from stale `open` to `fix-implemented-verification-pending` (Stage 2 native rebuild verification remains pending).

## Addendum 2026-12-08 (lane goal-a2-v6)

- Updated stale missing-file expectation in `test/01_unit/compiler/driver/requested_entry_test_tree_spec.spl` to match fail-closed `driver_entry_source_read_v1` (commit `6c66b29c293`) using `test/fixtures/compiler/entry_closure_empty_source.spl` and `driver_entry_source_read_v1("./test/does_not_exist.spl").is_err()`.
- Re-verified `test/01_unit/compiler/driver/requested_entry_test_tree_spec.spl` (`1/1` PASS in `--mode=interpreter` on ARM64 Linux).
- Status remains `fix-implemented-verification-pending` (`wait-verify`): Stage 2/3 pure-Simple binary `native-build <abs>/test/.../x.spl` verification remains pending.

## Addendum 2026-12-14 (Wave 7 Lane 4, rc-74)

- Verified fix ancestry (`6c66b29c29` and `f8ad54b284` are ancestors of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`) and zero active workarounds in `src/` (`src/compiler/80.driver/driver_entry_closure_core.spl:2981` is an explanatory docstring only).
- Verified `simple-bootstrap-1.0.0-rc.74-linux-aarch64` `native-build --entry-closure --backend llvm` with absolute `/test/` entry paths:
  - `$WT/test/01_unit/app/provider_cli/fixtures/provider_hello.spl`: built and ran `hello`, `exit=0`.
  - `$WT/test/fixtures/repro/verify_sweep/b0_f.spl`: built and ran `PASS`, `exit=0`.
  - `$WT/test/fixtures/compiler/entry_closure_empty_source.spl` (0 bytes): failed closed `exit=1` (`collected zero source files`).
- Verified dual specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):
  - `test/01_unit/compiler/driver/requested_entry_test_tree_spec.spl`: `1/1` PASS.
  - `test/01_unit/compiler/driver/absolute_test_tree_entry_admission_prevention_spec.spl`: `2/2` PASS.
