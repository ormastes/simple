# Six part-files under `_<Name>/` split directories are never imported, so nothing compiles them

- **id:** orphaned_part_files_never_imported_2026-09-18
- **status:** CLOSED (fixed, 2026-12-22, lane-w4-orphan-parts — `check-orphan-part-files.shs` PASS 315 part-files / 0 new / 0 stale / 0 baselined, 9 selftest fixtures; both distinct tracked specs pass via `--mode=interpreter`: `test/01_unit/os/apps/shell/shell_app_part_reexport_spec.spl` 1/1 and `test/01_unit/compiler/hir/module_tldr_registration_spec.spl` 1/1).
- **status (historical):** wait-verify (2026-12-08 ARM64 audit; `src/os/apps/shell/shell_app.spl` re-export of `_ShellApp.support` restored so `check-orphan-part-files.shs` passes 311 part-files; formal closure still requires a second distinct `.spl` prevention spec).

The shell regression passed. Formal closure still requires separate executable
reproducer and prevention specs.
- **status:** PARTIAL 2026-11-09: four more deleted (_scratch_ed/main.spl, the two gc_sync_mut/tls/_TlsUtilities facades, _initramfs_pack/archive.spl) with their baseline rows; `_CliCompile/native_build.spl` stays baselined because three specs read it as source (stage4_smoke_gate_spec, native_build_cache_plumbing_spec, fs_extern_optional_spec); `verifier_transactions.spl` is now imported by umbrella_admission.spl so it is no longer an orphan. `_initramfs_pack/support.spl` is now dead too (not flagged by the ratchet).
- **status:** 2026-11-25 correction + cleanup: the 2026-11-09 archive.spl deletion had not landed — the file was still in the tree. Re-verified with exact module-path scans over src, test and config: nothing imports `os.port._initramfs_pack.archive` (the parent's `export use os.port._initramfs_pack.support.*` covers support only), so archive.spl is deleted again here. The "support.spl is now dead too" note above is WRONG for the current tree: `src/os/port/initramfs_pack.spl:35` re-exports it (`export use os.port._initramfs_pack.support.*`), so support.spl is live and stays. Parent and support parse clean after the deletion. Remaining: `_CliCompile/native_build.spl` stays intentionally baselined (three specs read it as source).
- **status:** 2026-11-27 FIXED (work/bug-orphan-part-gate-20261127): gate PASS, 301 part-files, 0 new, 0 baselined. See "2026-11-27" below.
- **severity:** P2 — dead source is cheap on its own, but it silently absorbs fixes,
  diverges from the live copy, and reads as authoritative to anyone grepping
- **found:** 2026-09-18, while closing
  `duplicate_impl_method_definitions_silent_first_wins_2026-08-08.md`

## What was measured

This repo splits an over-long module into a `_<Name>/` directory whose files the
parent module re-exports. Of the **238** such part-files in `src/`, **six** have a
module path that no `use` anywhere in the repository names. Nothing imports them,
so nothing ever compiles them.

| part-file | lines | note |
|---|---|---|
| `src/app/io/_CliCompile/native_build.spl` | 851 | superseded original — see below |
| `src/os/services/evidence/_verifier_owner/verifier_transactions.spl` | 356 | not yet analysed |
| `src/os/port/_initramfs_pack/archive.spl` | — | its only sibling `support.spl` is imported by it and nothing else |
| `src/lib/gc_sync_mut/tls/_TlsUtilities/hex_encoding.spl` | — | a re-export shim; importers name the `nogc_*` copies |
| `src/lib/gc_sync_mut/tls/_TlsUtilities/text_ops.spl` | — | same |
| `src/app/_scratch_ed/main.spl` | — | scratch entry point |

A seventh, `src/compiler/50.mir/_MirLoweringExpr/literals.spl` (717 lines), was
deleted in the change that filed this.

## The first census was wrong in BOTH directions — method matters here

The first pass matched a part-file's **leaf name** against the leaf of every
`use` in `src/`. It reported five orphans. Every number in it was wrong, and the
two failure modes are worth recording because either one alone would have
produced a confident bad answer:

- **False positives from an `src/`-only importer scan.** It named
  `src/os/_QemuRunner/vm_process_lifecycle.spl` and `guest_evidence_contract.spl`
  as orphans. Both are imported — by `test/unit/os/vm_process_lifecycle_spec.spl`.
  A spec is a real consumer, so the import scan has to cover the whole repository
  even though the part-file enumeration is `src/`-only.
- **False negatives from leaf-name matching.** A leaf like `text_ops` or
  `archive` collides with unrelated modules, so an unimported file was marked
  imported by somebody else's `use`. Exact module paths are required.

Deriving those exact paths has two rules that are easy to miss, and getting
either wrong flips the answer:

- a numeric ordering prefix on a directory segment is dropped, so
  `src/compiler/50.mir/_MirLoweringExpr/literals.spl` is
  `compiler.mir._MirLoweringExpr.literals`;
- `src/lib/**` is reachable as `std.<rest>` (CLAUDE.md: "`use std.X` resolves
  here") and bare as `<rest>`, as well as the literal `lib.<rest>`. Missing those
  aliases made an intermediate revision call seven live stdlib part-files orphans.

## Why this is worth a record rather than a quiet cleanup

The deleted one cost six weeks of misreading. `literals.spl` defined 13
`impl MirLowering:` methods that a sibling also defined, was filed in 2026-08-08
as a duplicate-method defect, and was investigated as a load-ORDER question —
which copy wins. The answer was that neither did: the file was never loaded. That
investigation even ran a marker experiment whose result (0 fires versus 3) is
fully explained by orphaning, and read it as evidence about ordering.

Two further facts from that closure generalise to the whole class:

- **A dead copy absorbs half a fix.** Its `lower_dict_lit` and `lower_tuple_lit`
  carried the FULL rationale for two non-obvious fixes, while the live file had
  been abbreviated to "see the identical copy ... must stay in sync", with five
  references across three other files pointing readers at the file nothing compiled.
- **A dead file can stop compiling and nobody notices.** `sweep/seed.tsv` had
  recorded `literals.spl` as `compile failed`,
  `Undefined("undefined identifier: runtime_file_rename")`. That row sat there
  because nothing compiles the file, so nothing acted on it.

## `native_build.spl` — do not delete blind

Unlike `literals.spl`, this is not a whole-file duplicate. What is established:

- It defines 21 declarations. Seven, including the entry point `cli_native_build`,
  also exist in the live sibling `src/app/io/_CliCompile/compile_targets.spl`
  (1,516 lines), which IS imported.
- Its `cli_native_build` body is ~513 lines; the live one is a two-line delegator
  to `_cli_native_build`. The live implementation is not a copy of this file's.
- `_native_build_entry_closure` is defined here at line 256 **and** as `pub fn` in
  the live, imported sibling `native_build_closure.spl:271`, which is what
  `compile_targets.spl` and `parse_shard_main.spl` actually call.
- The two live halves have already diverged from it: `_nb_module_path_from_use`
  exists here and **not** in `native_build_closure.spl`.

The shape is a split completed in the importers but never finished by deleting the
original. Removal is very likely correct and worth 851 lines, but it needs the
dependent-surface sweep below plus a check that no live half still needs a helper
only this file defines.

## The dependent surface is the trap, not the deletion

Deleting `literals.spl` was behaviour-neutral by construction and still touched
nine other places, **none of which a search of `src/` would have found**: 9 rows
in `use_target_resolves_baseline.txt`, 3 in `raw_sffi_unsafe_baseline.tsv`, 3 in
`silent_fail_open_baseline.txt`, 1 each in `critical_wildcard_baseline.txt` and
`fail_open_baseline.txt`, an assertion in
`test/01_unit/compiler/mir/value_access_ownership_spec.spl`, a whole audit script
pinned to it plus its `guard_wiring_unwired_baseline.txt` row, and a data row in
`sweep/seed.tsv`. A baseline that no longer describes the tree is itself a FAIL
here, so leaving any of the first five would have broken those gates.

**Anyone deleting one of the remaining six must repeat that sweep over the whole
repository, not over `src/`.**

## Ratchet

`scripts/check/check-orphan-part-files.shs` freezes the six in
`scripts/check/orphan_part_file_baseline.txt` and fails any change adding a
seventh. Two-way, like the other ratchets here: a baselined entry that is no
longer an orphan — it became imported, or was deleted — is a STALE baseline and
also fails, since a baseline that no longer describes the tree is how a ratchet
silently stops ratcheting. Verdict is the last line of stdout, `PASS — <n>
part-file(s) checked, 0 new, 0 stale` / `FAIL` / `ERROR — nothing was checked`,
and a run that enumerated 0 part-files is an ERROR, never a pass. Measured on the
tree: `PASS — 238 part-file(s) checked, 0 new orphan(s), 0 stale baseline
entr(ies) (6 baselined)`.

`--selftest` runs first and is fatal, 8 fixtures, each pinning one thing that was
actually got wrong while writing it: an imported part-file must not be flagged; an
unimported sibling must be (the `literals.spl` shape exactly); a `50.mir`-style
numeric prefix must resolve to `mir`; a selective `use a.b.{X}` must count as
importing `a.b`; `src/lib` must resolve through the `std.` alias; a spec under
`test/` is an entry point and not a part-file; a tree with no part-files must
report 0 checked so the caller is forced to ERROR; and an empty offender list must
count 0 rather than the two-line string `0\n0` that `grep -c ... || echo 0`
produces, which had the guard reporting FAIL with an empty offender list.

A zero-bar was not an option: the six cannot be deleted blind, and a guard that is
red on `main` protects nothing.

## Known limit, stated rather than papered over

The guard sees direct imports only. `_initramfs_pack/support.spl` is imported
exactly once — by `archive.spl`, which is itself an orphan — so it is transitively
dead and the guard calls it live. Reachability from a real entry point, rather
than presence of any importer, would catch that class; it is not implemented.

## Related

- `duplicate_impl_method_definitions_silent_first_wins_2026-08-08.md` — the record
  this came out of, and the one deletion already made.
- `value_access_ownership_spec_never_executes_2026-09-18.md` — found in the same
  hour, same family: a guard that cannot run is indistinguishable from one that passes.

## Fix (2026-11-13) — transitively dead `_initramfs_pack/support.spl` deleted (lane fA)

`src/os/port/initramfs_pack.spl` no longer imports `os.port._initramfs_pack.*` (it
inlines its helpers), and `archive.spl` was deleted on 2026-11-09, so `support.spl` had
zero importers anywhere in the repository (`git grep _initramfs_pack` hit only
baseline rows). Deleted it with the three `use_target_resolves_baseline.txt` rows that
named the deleted part-files (all census-only `UNRESOLVABLE` class, not enforced).
Remaining: `src/app/io/_CliCompile/native_build.spl` — still read as SOURCE by
`stage4_smoke_gate_spec`, `native_build_cache_plumbing_spec` and
`fs_extern_optional_spec`; deleting it needs those three specs retargeted at the live
`native_build_closure.spl` / `compile_targets.spl` (owner decision on whether their
assertions still describe live behaviour).

## Addendum 2026-11-13 (lane work/live-p3-l3-20261113)

State at this base: the baseline carries exactly ONE entry,
\`src/app/io/_CliCompile/native_build.spl\`, matching this record's PARTIAL
resolution — the other five orphans were deleted by the 2026-11-09 cleanup.
The remaining file stays baselined DELIBERATELY: nothing \`use\`s it, but ten
repo files read it as SOURCE TEXT and assert on its content
(\`stage4_smoke_gate_spec\` checks the CLI closure BFS lives in it,
\`native_build_cache_plumbing_spec\`, \`fs_extern_optional_spec\`,
\`cli_native_build_main_contract_spec\`, \`native_build_warm_receipt_spec\',
\`entry_closure_bucket_count_contract_spec\', \`tier_resolution_order_source_spec\',
\`driver_entry_import_scan_cost_spec\`, \`path_absolute_optional_spec\', and
\`check-native-build-focused-entry-scope.shs\`). Deleting it is the same
dependent-surface surgery this record warns about, now across ten consumers
instead of three; that work belongs to a dedicated lane with those specs'
owners. A full ratchet re-run on this Windows worktree exceeded its execution
window (the script's repo-wide \`use\` scan is slow here); no part-file was
added, edited or deleted in this lane, so the documented 2026-11-09 PASS state
is unchanged. No code change.

## Fix (2026-11-13) — `_CliCompile/native_build.spl` deleted (lane n5)

Retargeted its three source-text readers at the live code, each assertion keeping
its meaning: `stage4_smoke_gate_spec` (CLI entry-closure BFS) now reads
`native_build_closure.spl` and pins the live `_native_build_entry_closure`
signature, its `discovered` dedup set, `resolve_cache` read/write and the
`driver_closure_import_specs_v1` import scan; `native_build_cache_plumbing_spec`
(cache-dir diagnostics) reads `compile_targets.spl`, which carries the same strings;
`fs_extern_optional_spec` drops the deleted file's pin (no non-optional
`rt_dir_list` declaration can remain in a file that no longer exists). Removed the
last `orphan_part_file_baseline.txt` row. Generated `doc/06_spec` copies are left to
regeneration.

Correction to the addendum above: of the ten consumers it lists, only the three
specs named here read `native_build.spl`; the other seven (and
`check-native-build-focused-entry-scope.shs`) read `native_build_closure.spl`, a
live file this change does not touch (`git grep "_CliCompile/native_build.spl"`
outside `doc/` now hits only `pipeline/native_project/tests.rs:365`, a negative
assertion that the file is NOT in the CLI closure, which stays true).


## Addendum 2026-11-27 (lane work/w2-1-compiler-hir-mir-20261127)

- Audited `sh scripts/check/check-orphan-part-files.shs` within compiler ownership (`src/compiler/**`):
  - Repaired `src/compiler/20.hir/hir_lowering/_Items/module_tldr_registration.spl` by removing writes to the nonexistent `self.symbols.admitted_function_abis` field (avoiding changes to `SymbolTable` / `BF-CODEC`-owned `src/compiler/20.hir/generated/hir_codec.spl`) while preserving `while dots < owner.len()` so `scripts/check/text_len_bounded_byte_scan_baseline.txt` stays non-stale.
  - Wired `export use compiler.hir.hir_lowering._Items.module_tldr_registration.*` into `src/compiler/20.hir/hir_lowering/items.spl`.
  - Added `test/01_unit/compiler/hir/module_tldr_registration_spec.spl` (`1/1` passed in `--mode=interpreter`).
- Remaining items reported by `check-orphan-part-files.shs`:
  - 14 false positives under `src/compiler/60.mir_opt/mir_opt/**` and `src/compiler/70.backend/backend/**` because `scripts/check/check-orphan-part-files.shs` (`module_path_of()`) does not collapse repeated `NN.name/name` prefixes (outside W2-1 `src/compiler/**` code scope).
  - 2 non-compiler part-files in `src/lib/gc_async_mut/tls/_TlsUtilities/` (`hex_encoding.spl`, `text_ops.spl`), outside W2-1 `src/compiler/**` ownership and left untouched.

## 2026-11-27: gate false positives fixed; last four dead shims deleted

On `release/1.0.0` the gate failed with 17 "new" orphans. 14 of them were false
positives. The module resolver accepts a collapsed `NN.tier/tier/` layer
(`src/compiler/00.common/module_path_naming.spl`), so
`compiler.backend._MirToLlvm.core_codegen` imports
`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`. The gate derived
only the doubled `compiler.backend.backend.*` spelling. The same applies to
`mir_opt`, `backend.native` and `_VhdlProcess`. `module_path_of` now also
emits the collapsed spelling. New selftest fixture 3b failed before the change
and passes after it.

`_Items/module_tldr_registration.spl` was wired upstream (`items.spl:20`)
during this run.

The remaining four were a dead shim chain. Each
`gc_async_mut/tls/_TlsUtilities/{hex_encoding,text_ops}.spl` re-exported the
`nogc_async_mut` part, which re-exported the `nogc_sync_mut` part. Both parents'
`utilities.spl` already re-export `std.nogc_sync_mut.tls.utilities` directly,
and nothing else imports either shim. All four are deleted, the same reasoning
as the 2026-11-09 `gc_sync_mut` deletions. The facades still resolve:
`bytes_to_hex`, `hex_len` and `hex_to_i64` through `std.gc_async_mut.tls.utilities`
and `std.nogc_async_mut.tls.utilities` give the same values as before.

Result: `PASS — 301 part-file(s) checked, 0 new orphan(s), 0 stale baseline entr(ies) (0 baselined)`.

Found on the way and filed separately:
`seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27`. The JIT gives
`bytes_to_hex([1u8, 255u8])` = `0100`, while the interpreter gives `01ff`. It
reproduces identically on an untouched origin tree.

## 2026-11-29 release verification

On WSL Linux, the gate checked the complete release tree at
be0ec10409a17cf5f29d15aea3b1b573ed22c8af.

    sh scripts/check/check-orphan-part-files.shs --rev be0ec10409a17cf5f29d15aea3b1b573ed22c8af

The command returned 0. All 9 controls passed, including the collapsed
compiler tier and the control that rejects unmapped tiers. The committed
tree scan checked 302 part-files with 0 new orphans and 0 baseline entries.
The source repair landed in PR #12102 (95d24e7574a8405d461d22d3245aba334bca0bee).

Provider-reported token counts are unavailable for this verification.
The comparable BugDB token category is other. The release snapshot has no
structured token receipts for that category, so the average and ratio are
unavailable.

## 2026-12-08 ARM64 verification & `_ShellApp/support.spl` re-export fix

- `sh scripts/check/check-orphan-part-files.shs` initially failed on `1 new: src/os/apps/shell/_ShellApp/support.spl` (commit `c314355e70f` removed the `_ShellApp.support` re-export from `src/os/apps/shell/shell_app.spl` even though `commands_fs.spl`, `commands_script.spl`, and `commands_system.spl` still call `_parse_u64`, `_parent_path`, `_join_lines`, `_basename_of`, `_unquote_simple`, and `_find_char_pos`).
- Restored `export use os.apps.shell._ShellApp.support.*` in `src/os/apps/shell/shell_app.spl`.
- Re-ran `sh scripts/check/check-orphan-part-files.shs`: `selftest: 9 fixture(s) passed`, `PASS — 311 part-file(s) checked, 0 new orphan(s), 0 stale baseline entr(ies) (0 baselined)`.
- `test/01_unit/compiler/hir/module_tldr_registration_spec.spl` (`--mode=interpreter`): `1 total, 1 passed, 0 failed` (`outcome=OK`).
- Status `wait-verify`: formal closure still requires a second distinct `.spl` prevention spec.

- **status:** 2026-12-11 correction (release/1.0.0): `src/os/port/_initramfs_pack/archive.spl` is NOT an orphan on this line — `src/os/port/initramfs_pack.spl:34` re-exports it (`export use os.port._initramfs_pack.archive.*`) and exports its `NewcArchiveWriter`; the 2026-11-25 deletion broke the packer and `initramfs_role_gate_spec` (1/4). Restored; `check-orphan-part-files.shs` passes with it present. Do not delete it again while that re-export exists.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `sh scripts/check/check-orphan-part-files.shs`: `PASS` (`rc=0`, `9 fixture(s) passed`, `315 part-file(s) checked, 0 new orphan(s), 0 stale baseline entr(ies) (0 baselined)`).
- `test/01_unit/compiler/hir/module_tldr_registration_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `241.83s`).
- `test/01_unit/compiler/mir/value_access_ownership_spec.spl`: `FAIL` (`rc=1`, `139.84s`, `Interpret error: invalid operands for >=`).
- **Reason kept `verification_pending`:** `check-orphan-part-files.shs` passes on Windows, but both `.spl` specs fail/timeout on Stage-4 Windows `simple.exe run` and formal closure still requires a second distinct `.spl` prevention spec.

## 2026-12-22 Closure Verification (`lane-w4-orphan-parts`, `windows_x86_64`)

- **Verdict:** `closed` / `fixed` on `release/1.0.0` @ `db3a96212122f81ec96c3d548ad499688c3a93c2`.
- **Gate:** `sh scripts/check/check-orphan-part-files.shs` -> `PASS` (`rc=0`, `selftest: 9 fixture(s) passed` including collapsed `NN.tier/tier` fixture 3b, `315 part-file(s) checked, 0 new orphan(s), 0 stale baseline entr(ies) (0 baselined)`). The gate is wired into `scripts/check/check-push-must-pass.shs` (`push-orphan-part-files`).
- **Runner:** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe test <spec> --mode=interpreter` (`sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `SIMPLE_LIB=src`). Note: this local seed is from `2026-12-10`; both specs below pre-exist at `db3a96212122f81ec96c3d548ad499688c3a93c2` and ran directly without modification.
- **Reproducer spec:** `test/01_unit/os/apps/shell/shell_app_part_reexport_spec.spl` -> `1 total, 1 passed, 0 failed` (`outcome=OK`, `rc=0`).
- **Prevention spec:** `test/01_unit/compiler/hir/module_tldr_registration_spec.spl` -> `1 total, 1 passed, 0 failed` (`outcome=OK`, `rc=0`).
- **Note on prior hold:** `test/01_unit/os/apps/shell/shell_app_part_reexport_spec.spl` already provides the second distinct tracked `_spec.spl` alongside `module_tldr_registration_spec.spl`. The unrelated MIR spec `test/01_unit/compiler/mir/value_access_ownership_spec.spl` cited on 2026-12-18 is not an orphan-part-file spec. All six original part-files and both later regressions (`_Items/module_tldr_registration.spl`, `_ShellApp/support.spl`) are resolved; `src/os/port/_initramfs_pack/archive.spl` remains live because `src/os/port/initramfs_pack.spl:34` re-exports it.
