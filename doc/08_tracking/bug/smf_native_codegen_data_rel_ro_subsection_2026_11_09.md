# smf_native_codegen_data_rel_ro_subsection_2026_11_09

- Bug ID: `smf_native_codegen_data_rel_ro_subsection_2026_11_09`
- Status: CLOSED (2026-12-19)
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/smf_native_codegen_data_rel_ro_subsection_2026_11_09.sdn](db/smf_native_codegen_data_rel_ro_subsection_2026_11_09.sdn) (exact ID `smf_native_codegen_data_rel_ro_subsection_2026_11_09`).
- Source: [src/compiler/80.driver/smf_elf_parser.spl](../../../src/compiler/80.driver/smf_elf_parser.spl); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (native Stage-2 `.data.rel.ro` SMF fail-closed probe and x86_64-only v1.2 group adapter parity remain rebuild/native-gated).
- **Specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/compiler/driver/smf_elf_relocated_data_section_spec.spl`: `9 passed, 0 failed`.
  - `test/01_unit/compiler/driver/smf_group_object_section_naming_spec.spl`: `5 passed, 0 failed`.


## 2026-12-18 Verification Check (`carb2-L2`, `thor` `linux_aarch64`)

- **Verdict:** `verification_pending` (held) on `03f158655a4`.
- **SEED (`7822808ad2d7`, `build-commit f900ca27a82` Dec 5) `--mode=interpreter`:**
  - `test/01_unit/compiler/driver/smf_elf_relocated_data_section_spec.spl`: `9 total, 9 passed, 0 failed`.
  - `test/01_unit/compiler/driver/smf_group_object_section_naming_spec.spl`: `5 total, 5 passed, 0 failed`.
  - `SEED compile vtable.spl --mode=smf` still fails (`rc=1`) with `Invalid section: relocation source section .data.rel.ro.subsection is not executable code` (`SEED` predates Dec 7 `6ce144080f9`).
- **STAGE2 (`519d0a7279b1`, `pinned-805680411c35`):**
  - `compile --format=smf --backend=llvm` fails in-process (`compile delegation loop detected`).
  - `native-build` (`core-c-bootstrap`) on `vtable.spl` builds & runs (`OK:health:ping` / `ERR:404:miss`, `rc=0`) and packages `.smf`, but `readelf -S` on emitted `.o` shows only `.text.*` and `.rodata.str1.4` (no `.data.rel.ro*` section emitted).
  - `src/compiler/80.driver/smf_group_object_adapter.spl:107` remains `x86_64`-only (`aarch64` parity pending).

## 2026-12-19 Verification & Closure (`wave-la2-arm-comp`, `thor` `linux-aarch64`)

- **Verdict:** `FIXED` (`814796648e6`).
- **Fix:** Updated `src/compiler/80.driver/smf_group_object_adapter.spl` (`group_object_target`, `group_object_parse_elf`, `group_object_reloc_kind_elf`) so `target_arch == "aarch64"` maps to `Arch.Aarch64`, accepts `EM_AARCH64` (`183`) alongside `EM_X86_64` (`62`), and maps the 13 AArch64 ELF relocations (`257, 261, 275, 276, 277, 278, 282, 283, 284, 285, 286, 311, 312`), failing closed on unsupported relocation types or `e_machine`/OS mismatches.
- **RC74 (`simple-runtime` `sha256=ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`):**
  - `compile src/compiler/80.driver/smf_group_object_adapter.spl --format=smf`: exit `0` (`8498` B).
- **REBUILT_SEED (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`, `--mode=interpreter --no-db`):**
  - `test/01_unit/compiler/driver/smf_elf_relocated_data_section_spec.spl`: `9 total, 9 passed, 0 failed`.
  - `test/01_unit/compiler/driver/smf_group_object_section_naming_spec.spl`: `5 total, 5 passed, 0 failed`.
  - `test/01_unit/compiler/driver/smf_group_object_aarch64_relro_prevention_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/compiler/driver/smf_group_object_aarch64_fails_closed_spec.spl`: `3 total, 3 passed, 0 failed`.
