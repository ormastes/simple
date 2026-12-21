# parser_cli passes an f64 to expr_float_lit(value: text) — cranelift call-ABI reject (2026-11-06)

**Status:** CLOSED (2026-12-21 — Stage-4 LLVM & Cranelift default-profile E-TYPE-FLOAT-TEXT rejection + compile-gate spec passed; see `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_2026-12-21.md`)
**Earlier status:** fix-implemented-verification-pending (2026-11-06; closes when a Stage 2 `compiler_cli_build` row passes)

Found while verifying `mir_generic_trait_bound_receiver_unresolved_2026-11-06`: a Stage 2 compiler
built from release/1.0.0 + that fix lowered the whole `tldr_table_fill_v1.spl` closure through MIR
(`[mir] 285/285`), then the cranelift backend rejected the module set:

    [cranelift] E-BACKEND-CRANELIFT-CALL-ABI: call to compiler.frontend.core._AstExpr.nodes.expr_float_lit
      in compiler.frontend.core.parser_cli.parse_cli_option_value: arg 0 is f64 but the callee declares i64

Source: `src/compiler/10.frontend/core/parser_cli.spl:226`
`val fexpr = expr_float_lit(fval.to_float(), 0)` while
`src/compiler/10.frontend/core/_AstExpr/nodes.spl:601` declares `fn expr_float_lit(value: text, span_id: i64)`.
The caller converts the text to a float and the callee wants the text. Expected to be the next
`compiler_cli_build` blocker after the generic-receiver MIR fix. Not caused by that fix (non-generic
callee, untouched path); the run-10 Stage 2 stopped earlier in MIR and never reached the backend.

Likely fix: pass `fval` (the text) instead of `fval.to_float()`; also ask why the type checker
admitted an f64 argument for a `text` parameter.

## Fix (2026-11-06)

`parser_cli.spl:226` now passes the token text: `expr_float_lit(fval, 0)`. The callee stores
the literal as text (`expr_f_val[idx] = value`, `expr_text_set(idx, "F", value)`), and the
primary-expression parser already calls it that way (`_ParserPrimary/primary_expr.spl:457`), so
the caller was wrong, not the signature.

Red -> green, run-10 Stage 2 compiler (sha256 `43f9a6fc68ac232f...`), the phase-C
`compiler_cli_build` argv shape (`native-build <entry> --backend=cranelift --low-memory
--threads 2`, `SIMPLE_FILE_WORKERS=0 SIMPLE_BOOTSTRAP=1`, 16G cgroup), entry
`src/compiler/10.frontend/core/parser_cli.spl`:

- before: `[cranelift] E-BACKEND-CRANELIFT-CALL-ABI: call to ...expr_float_lit in
  ...parse_cli_option_value: arg 0 is f64 but the callee declares i64`, worker SIGABRT.
- after: no CALL-ABI error; every module reaches codegen and the build stops only at the
  link (`undefined symbol: __simple_main`), expected for an entry with no `main`.

## Open side findings (not fixed here)

- The type checker admitted an `f64` argument for a `text` parameter; only the backend
  call-ABI check caught it.
- After the CALL-ABI error the worker died with SIGABRT (-134) and the driver reported
  "worker terminated with signal 6 ... NOT a compile failure" plus an attributed ICE, i.e.
  a genuine compile error was classified as a worker crash.

## Wave 7 Lane 1 Verification Receipt (2026-12-14, rc-74)

- Status: `verification_pending` (`P1`).
- Fix ancestor check: `31b88dbb9ba` (`src/compiler/10.frontend/core/parser_cli.spl:226`) is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505` (`rc-74` digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`).
- Source `@workaround` check: zero `@workaround` / `# WORKAROUND` markers for this bug remain in `src/`.
- Primary `parser_cli` verification on `$RC74_SIMPLE`:
  - `compile src/compiler/10.frontend/core/parser_cli.spl --format=smf`: PASS (`exit=0`, `177/177` modules).
  - Authored `test/01_unit/compiler/frontend/parser_cli_float_lit_spec.spl`: PASS (`3/3` on `rc-74 --mode=interpreter`).
  - Note: `native-build --entry-closure` of `parser_cli` on `HEAD` is blocked by unrelated `src/compiler/10.frontend/core/ast.spl:91` (`[hir-reexport-chase-unresolved]` for `_decl_pool_promote_i64`/`_decl_pool_promote_text` deleted by `e3f0d9df087`).
- Side findings tested on `$RC74_SIMPLE` (passing `f64` `1.5` into `fn take_text(s: text) -> i64`):
  - `compile --format=smf` (default profile): STILL ADMITTED (`exit=0`; `Advisory` pass severity drops HM mismatch).
  - `compile --format=smf` (`SIMPLE_TYPECHECK_PROFILE=critical`): REJECTED (`exit=1`, `[typecheck] ... type mismatch`).
  - `native-build --backend llvm --entry-closure` (both default and cold-cache `SIMPLE_TYPECHECK_PROFILE=critical`): STILL ADMITTED (`build exit=0` in `35.97s` / peak RSS `763924 KiB`); running the emitted binary crashes with `SIGSEGV at address 0x3ff8000000000000` (`exit=139`).
  - `native-build --backend cranelift --entry-closure`: producer capability trap `spl_cranelift_new_aot_module_config_v2` (`exit=-134`).
  - Authored `test/01_unit/compiler/type_infer/f64_into_text_param_receipt_spec.spl`: PASS (`3/3`); existing `test/01_unit/compiler/backend/cranelift_aot_call_abi_refusal_spec.spl`: PASS (`6/6`).

## Wave 10 Lane 2 Default-Profile Gate Fix (2026-12-15)

- Fixed the default-profile `f64 -> text` / `f32 -> text` / `text -> f64` side finding in `src/compiler/80.driver/hir_typecheck_consumer_v1.spl` (`typecheck_type_is_float_v1`, `typecheck_type_is_text_slot_v1`, `typecheck_error_is_float_text_mismatch_v1`, and shared `_mandatory_abi_mismatch_msg_v1`) so both `collect_module_typecheck_receipt_v1` and `collect_module_fn_value_receipt_v1` emit mandatory `E-TYPE-FLOAT-TEXT` errors under every `TypecheckPassSeverity` including `Advisory`.
- Updated `test/01_unit/compiler/type_infer/f64_into_text_param_receipt_spec.spl` and authored `test/01_unit/compiler/driver/typecheck_float_text_default_compile_gate_spec.spl` covering single-module, cross-module, optional `text?`, reverse `text -> f64`, clean text, and non-blocking `i64 -> text` control cases.
- Parse + HIR lowering of `hir_typecheck_consumer_v1.spl` passed inside a 661-module `rc-74` build; status stays `verification_pending` until rebuilt `P4` producer runs native `take_text(1.5)` rejection and `simple test` on the SSpecs.
