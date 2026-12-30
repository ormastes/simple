# Compatibility aliases retained unreachable targets

- **Status:** wait-verify (2026-12-08: ELF + pure-Simple COFF/Mach-O GC specs pass 3/3 and 2/2 on ARM64 Linux; Mach-O Stage 4 projection and COFF/native Windows remain pending)
- **Observed:** referencing one generated compatibility alias retained the whole `_stubs.o` text section, pulling unrelated aliases and their optional unresolved targets into strict links.
- **Cause:** generated assembly placed every trampoline in the same executable section, defeating linker section garbage collection.
- **Fix:** emit one executable section per generated symbol on ELF/COFF targets and enable Mach-O symbol subsections; native Windows keeps its existing C `-ffunction-sections` path. Only the ELF path is currently qualified: Mach-O request projection does not yet dead-strip these atoms, and COFF has directive-only evidence.
- **Regression:** a Linux linker probe uses one alias while an unreferenced sibling jumps to a nonexistent target; `--gc-sections` must discard the sibling and produce a runnable binary.
- **Remaining portability risk:** native-Windows strict compatibility candidates still use the separate C stub-body path instead of signature-preserving trampolines; add a Windows link/run regression before claiming parity.

## Verification note 2026-11-25 (code inspection; execution environment-blocked)

Re-inspected on release/1.0.0 @ 1980cba75de (Windows host):

- The per-symbol-section fix now exists for all three targets in the seed's
  stub generator: ELF `.text.stub_<i>` and COFF `.section .text$stub_<i>,"xr"`
  via `alias_gc_section()`
  (`src/compiler_rust/compiler/src/pipeline/native_project/stubs.rs:132-136`),
  Mach-O `.subsections_via_symbols` (stubs.rs:126), and the compat-alias path
  emits `.section .text$compat_alias_<i>,"xr"` (stubs.rs:1478).
- A pure-Simple linker behavioral spec now covers the previously
  directive-only side: `test/01_unit/compiler/linker/coff_macho_alias_subsection_gc_spec.spl`
  (#4647) pins COFF `$` subsection GC and Mach-O `-dead_strip` atom
  elimination. NOT executed in this session: the deployed seed binary's
  semantic phase rejects the current test runner's
  `@representation_boundary` decorator, so no spec can run via
  `bin/simple.exe test` on this host.
- Still open, unchanged: a Windows link/run regression through the seed's
  native-Windows C stub-body path (the "Remaining portability risk" above),
  and executed Mach-O Stage-4 projection evidence (macOS-only). Status line
  above remains accurate; this note records that the COFF/Mach-O emission
  and pure-Simple-linker spec coverage have since landed in source.

## 2026-11-29 macOS arm64 verification (`work/p3-mac-bugs-20261129`)

- Executed on macOS arm64:
  - `test/01_unit/compiler/linker/coff_macho_alias_subsection_gc_spec.spl` via `_work_overlay_root`: passed **3/3 examples, 0 failures** (`SPEC FILE VERDICT: outcome=OK declared>=3 executed=3 passed=3 failed=0`), covering COFF `.text$` GC, Mach-O `-dead_strip` + `retained_symbols` wiring, and `objtaker_section_dead_strip_eligible`.
  - Added and executed `sh test/01_unit/compiler/linker/macho_subsections_dead_strip_darwin_test.shs` with Apple `clang -Wl,-dead_strip` on an arm64 `.subsections_via_symbols` Mach-O alias fixture: `nm` confirmed `_compat_alias_dead` and `_nonexistent_missing_target` were stripped while binary ran `rc=0`.
- Status updated to `fix-implemented-verification-pending` in BugDB shard (native-Windows C stub-body link/run still Windows-host-only).


## Apple M4 Host Verification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- `macho_subsections_dead_strip_darwin_test.shs`: **PASS** (`PASS: Mach-O .subsections_via_symbols + -Wl,-dead_strip stripped dead compatibility alias (_compat_alias_dead) and executed cleanly (rc=0)`).
- `test/01_unit/compiler/linker/coff_macho_alias_subsection_prevention_spec.spl`: **2/2 PASS** (`26,953ms`).
- `test/01_unit/compiler/linker/coff_macho_alias_subsection_gc_spec.spl`: failed in interpreter (`Process exited with code 1`, `270,689ms`).

## Apple M4 Host Verification (2026-12-17, mac-closeout-f1)

- **Source / Binary:** `526e2b8687e25413eb7a00bc929d2757573034bc` / `cc3b1e9086a406a59ee5a683fa261084fe9df43a4cd8572265b63ae971c983fb` (`macos_aarch64`)
- `test/01_unit/compiler/linker/coff_macho_alias_subsection_prevention_spec.spl`: **2/2 PASS** (`36,255ms`, `40.92s` real, `1,187,758,080` B max RSS).
- `sh test/01_unit/compiler/linker/macho_subsections_dead_strip_darwin_test.shs`: **PASS** (`rc=0`, `2.30s` real, `34,258,944` B max RSS, `clang -Wl,-dead_strip` stripped `_compat_alias_dead`).
- `test/01_unit/compiler/linker/coff_macho_alias_subsection_gc_spec.spl`: **FAIL** (`42,376ms`, `1,618,624,512` B max RSS; `simple run` diagnostic: `HIR lowering error in src/compiler/70.backend/linker/coff/coff_link.spl:1791:29: unresolved name: coff_collect_directives`).
- Remains `verification_pending` (`windows_x86_64` COFF native link/run parity + `coff_link.spl:1791` import fix pending; Mach-O dead-strip & prevention verified).

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `coff_macho_alias_subsection_gc_spec.spl` and `_prevention_spec.spl` fail under `rc.71`. Remains `verification_pending` awaiting Windows COFF native link/run parity in `stubs.rs`.

## 2026-12-22 Wave Q3 verification & false-close hole fix (`linux_aarch64`)

- Base commit: `6cf648788ca05b658d01734fd5a251a34648fc90`, frozen bootstrap seed SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`.
- `test/01_unit/compiler/linker/coff_macho_alias_subsection_gc_spec.spl` (`--mode=interpreter --no-session-daemon`): `3 total, 3 passed, 0 failed` (`641ms`, `rc=0`).
- `test/01_unit/compiler/linker/coff_macho_alias_subsection_prevention_spec.spl` (`--mode=interpreter --no-session-daemon`): `2 total, 2 passed, 0 failed` (`294ms`, `rc=0`).
- `test/01_unit/compiler/linker/elf_alias_section_gc_spec.spl` (`--mode=interpreter --no-session-daemon`): `1 total, 1 passed, 0 failed` (`367ms`, `rc=0`).
- Note: `scripts/check/check-nvme-fw-xc-build.shs` referenced by historical criterion `fw_xc_elf_6_targets` is absent at `Q_BASE` (historical row preserved).
- **False-close hole plugged:** `tracking close bug compatibility_aliases_retained_unreachable_targets_2026-07-19 --dry-run` previously returned `allowed_route_complete` (`rc=0`) despite open blocker `win_coff_native_parity` and pending Mach-O Stage-4 projection. Added explicit non-vacuous `bug_scope_selectors` matching every `route_ref`, 2 unmet acceptance criteria (`win_coff_native_link_run`, `macho_stage4_projection_dead_strip`) with `not_run` receipts, and blocker `macho_stage4_projection`.
- Remains `verification_pending` (`tracking close` now refuses: `verification_pending`, `rc=1`). Evidence: `doc/08_tracking/evidence/wave_q3_vp_bug_drain_2026-12-22.md`.
