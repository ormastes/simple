# selfhosted_interpreter_array_builtin_methods_unresolved_2026-12-16

**Status:** fix-implemented-verification-pending (P1)

Observed on Windows 2026-12-16 with the natively built non-Stage-4 slim-core debug CLI built from release/1.0.0 source (phased-selfhost/p4-from-p3b/bin/simple-debug-nostage4.exe, sha256 1e25cb713a5ef0879fff1047c48e283c8dd83094eec3d6ee1f2ff76fc31e5b7f, version Simple v1.0.0-rc.1, passed the bootstrap Hello gate). run test/01_unit/lib/common/array_at_option_spec.spl gives: Interpret error ... unresolved method call: at (receiver kind array). run test/01_unit/lib/nogc_sync_mut/dns/dns_qtype_encoding_spec.spl gives: unresolved method call: length (receiver kind array) at src/lib/nogc_sync_mut/dns/wire.spl:75:28; candidates: lib.nogc_sync_mut.spec:to_have (candidate list as printed; may be truncated). Both specs pass on the Rust spec seed simple-local-20261205-lazyjit-beta.exe. The earlier .at() fix f18c5963132 was in the Rust seed interpreter. Pure-Simple interpreter: the error is raised at src/compiler/70.backend/backend/interpreter_control.spl:1935; the Value.Array method switch starts at :1355 (case len at :1356) and has a get/at arm at :1500 (interpreter_control.spl:1500-1507 answers only for exactly one Value.Int argument; anything else falls through to :1935); no arm named length was found by grep in that file. Why at still fails on this binary is not determined. Impact: these two specs fail, blocking Windows Stage-4 closure verification. Same error family as rc71_interpreter_array_colon_slice_unresolved_2026_12_01 (for slice); not a duplicate.

Shard: `db/selfhosted_interpreter_array_builtin_methods_unresolved_2026-12-16.sdn`. Status: fix-implemented-verification-pending (`CODE_SHA 91898e91aa13145476bd5e50ffc8d7a1af7d5b94`; `array_builtin_method_policy` unit specs pass on `rc.71`, end-to-end `array_at_option_spec.spl` + `dns_qtype_encoding_spec.spl` await rebuilt Stage-2/4 Windows CLI).


## 2026-12-17 Wave 3 L3 closure (`thor` `linux_aarch64`)

- **Status:** `closed` (`fixed`, §9 `allowed_common_global`; Windows Stage-4 qualification remains independent).
- Verified `6c812119505f` on rebuilt `STAGE2` (`805680411c35`, `linux_aarch64`) and `SEED`:
  - `STAGE2 run test/01_unit/compiler/backend/interpreter_array_length_at_repro_spec.spl`: 2/2 PASS.
  - `STAGE2 run test/01_unit/compiler/backend/interpreter_array_length_at_prevention_spec.spl`: 1/1 PASS.
  - `STAGE2 run test/01_unit/lib/common/array_at_option_spec.spl`: 11/11 PASS.
  - `STAGE2 run test/01_unit/lib/nogc_sync_mut/dns/dns_qtype_encoding_spec.spl`: 3/3 PASS.
  - `SEED test --mode=interpreter`: repro 2/2, prevention 1/1, `interpreter_array_length_spec.spl` 3/3, `array_at_option_spec.spl` 11/11, `dns_qtype_encoding_spec.spl` 3/3 PASS.

## 2026-12-18 Windows Stage-4 (P5) Qualification

- Verified on fixed Windows `P5` debug CLI (`phased-selfhost/p5-debug-20261216/bin/simple-debug.exe`, `sha256: 7B0E838EF6651F24043456219CF264E7F37598CCD6E3CEF9BCF374FE53005591`, `--mode=interpreter --no-db`):
  - `test/01_unit/lib/common/array_at_option_spec.spl`: 11/11 PASS.
  - `test/01_unit/lib/nogc_sync_mut/dns/dns_qtype_encoding_spec.spl`: 3/3 PASS.
  - `test/01_unit/compiler/backend/interpreter_array_length_at_repro_spec.spl`: 2/2 PASS.
  - `test/01_unit/compiler/backend/interpreter_array_length_at_prevention_spec.spl`: 1/1 PASS.
