# Driver path filters silently drop an explicitly requested entry file under test/ or doc/

**Filed:** 2026-12-12 (spec follow-up sweep for #16407, Fable review)
Status: CLOSED (P3)
**Area:** compiler driver (`src/compiler/80.driver/`)

Compiling a source file that lives under a `/test/` path, for example `build/test/...`,
through `smf_generate_and_record_v1` returns
`SMF compile produced no MIR modules; nothing to package`. The same source compiles
and packages fine under `build/sgrrc_<pid>/`.

The likely cause, not yet traced end to end, is the driver's path-substring filters:
- `driver_entry_closure_core.spl:3032`: single-file collect returns empty on
  `/test/`, `/tests/`, `/testdata/`, `/doc/` and `/verification/`;
- the same file at `:2931` and `:2969`;
- `driver_source_pipeline_loading.spl:260`.

The defect is that an explicitly requested entry file is silently dropped, and the
user then sees a misleading "no MIR modules" message. Any user project under a
directory named `test/` or `doc/` hits this. Fix one of two ways: exempt the
explicit entry from the filter, or fail with an error that names the filter.
When fixed, update the header of
`test/01_unit/compiler/80.driver/smf_generate_and_record_real_compile_spec.spl`
to cite this bug id instead of "cause not pinned".

## 2026-12-21 Wave N2 — Verified and Closed (`CLOSED (P3)`)

- Fix PR #16496 (`9ad0f273150`, commit `9a52dc9887b`) removed the packaging filters for explicitly supplied files in `src/compiler/80.driver/driver_entry_closure_core.spl` (`_driver_collect_sources`) while keeping bulk directory-walk filters intact. The header of `smf_generate_and_record_real_compile_spec.spl` already cites this bug id.
- `test/01_unit/compiler/80.driver/smf_generate_and_record_real_compile_spec.spl`: 3/3 PASS (rc=0, 23s, covering `build/test/sgrrc_<pid>/`, `build/doc/sgrrc_<pid>/`, and `build/smf` admit) on frozen seed (`--mode=interpreter`).
- `test/01_unit/compiler/80.driver/smf_interpret_cache_default_writer_admit_spec.spl`: 11/11 PASS (rc=0, 20s, CU-015 companion spec).
- Evidence: `doc/08_tracking/evidence/wave_n2_p2_p3_seed_vp_2026-12-21.md`.
