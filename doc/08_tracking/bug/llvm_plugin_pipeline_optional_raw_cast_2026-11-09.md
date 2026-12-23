# LLVM plugin PipelineOp raw optional destination fails strict bootstrap lowering

**Status:** CLOSED (2026-12-24): fixed and verified. Evidence: `doc/08_tracking/evidence/vpclean_l4i_newer_seed_2026-12-24.md`

A self-hosted Stage 2 (`e5941fe64de1`) builds the plugin object without an `E-OPT-CAST` line. The same Stage 2 refuses the unfixed cast
(`optional_raw_cast_refused.spl`) and accepts the repaired one (`optional_raw_cast_accepted.spl`), both in `test/fixtures/repro/vpclean_l4`.
Rust seed `457c6e4a4ba5` passes the reproducer and the prevention spec with the strict JIT. The Rust unit test was not run again since
2026-12-07. Later commits (`a0cfc0b7959`, `7b363626840`) changed how HIR lowering reads some optional names; seed `3165b851551b`, built from release `4741e5d4982` with both, gives the same results.
The two Windows results of 2026-12-18 are in `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24`.

Build Binaries run42551927286 and Phase Ladder run42551927129, source c72e2c57,
failed Linux and MinGW Stage2 at
`src/plugins/backend_llvm_lib/llvm_lib_translate_expr.spl`. HIR reports
`SIMPLE_JIT_STRICT: cannot cast an optional T? to i64 with as outside unsafe`
(ERR01). The failing source remains present at release576f847f83c.

The PipelineOp arm constructs `dest_opt: LocalId? = Some(dest)` and hands its
raw tagged word to `translate_call`. Its `dest_opt as i64` occurred in safe
code. The callee tests the Some discriminant before projecting the destination;
replacing this cast with `?? 0` would erase the Option tag and mishandle Some(0).

The repair binds the raw word in a value-bound `unsafe(capabilities: [ffi])`
expression containing only that cast. The call consumes the resulting integer.
The Option construction and callee decoding remain unchanged.

Rust HIR regression
`llvm_pipeline_optional_destination_keeps_narrow_unsafe_boundary` extracts the
actual production unsafe binding. It checks strict lowering accepts that block,
retains its i64 result and single-statement ffi boundary, rejects the original
safe cast, and rejects a second optional cast after the boundary. It also checks
the production call consumes the raw binding. The local retained Nov7 compiler
authorities predate the Nov9 strict rule and cannot prove these outcomes; the
new regression is not reported as executed under those older producers.

Before evidence: `D:/dev/wt/lint-audit-evidence-20261109/release-build-nov9.log`
lines1723 and3438. Successful validation requires the current Rust HIR test and
the previously failing plugin file to compile in the actual Stage2 boundary.

> Note, 2026-12-24: the row was closed without a new run of the Rust HIR test. Runs on a seed built from release
> `4741e5d4982` (`seed-rel-4741e5d`, sha256 `3165b851551b`) replaced it: the reproducer 1 of 1, the prevention spec 2 of 2,
> the accepted form and the refused form. They use the same cast check. They do not cover what only the Rust test asserts:
> that the bound value has the type `i64`, that the `unsafe` block holds one statement, and that the production call uses
> the raw binding. The last run of the Rust test was on 2026-12-07. The plugin file was compiled by Stage 2 `e5941fe64de1`.

## Verification Update (2026-12-07, Batch A1-V2, Linux ARM64)

- Rust HIR test `cargo test -p simple-compiler --lib llvm_pipeline_optional_destination_keeps_narrow_unsafe_boundary`: 1/1 PASS (compiled and passed against `src/plugins/backend_llvm_lib/llvm_lib_translate_expr.spl`).
- Seed SSpec under `SIMPLE_JIT_STRICT=1 --mode=interpreter`:
  - `test/01_unit/compiler/backend/call_origin_plugins_spec.spl`: 9/9 PASS
  - `test/01_unit/compiler/backend/llvm_lib_ssa_phi_nary_join_spec.spl`: 2/2 PASS
- Pending (`waiting_verify`): compile `src/plugins/backend_llvm_lib/llvm_lib_translate_expr.spl` inside the full Stage-2/Stage-3 plugin build boundary under `SIMPLE_JIT_STRICT=1`.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_JIT_STRICT=1`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/compiler/backend/llvm_lib_ssa_phi_nary_join_spec.spl`: FAIL (`rc=1`, `59.88s`, `phase 3 FAILED`: `missing module surface for plugins.backend_llvm_lib.llvm_lib_translate_expr`)
  - `test/01_unit/compiler/backend/call_origin_plugins_spec.spl`: TIMEOUT (`241.36s`, >240s bound)
- **Disposition:** Kept `verification_pending`. Both specs failed/timed out, and full Stage-2/Stage-3 plugin build verification under `SIMPLE_JIT_STRICT=1` remains pending.
