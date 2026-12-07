# @always_inline cross-module inlining drops the text-extern (ptr,len) ABI expansion

- **ID:** always_inline_cross_module_text_extern_abi_dropped_2026-11-06
- **Priority:** P1 (stage3 F3 / phase-4 group E crash)
- **Status:** FIXED (2026-12-07, `goal-a3-a1-v1`) — verified on seed MIR/LLVM specs and Stage-3 ARM64 Linux LLVM `native-build`. Source guard: the 4 plain
  `env_get("SIMPLE_MIR_FIELD_TRACE")` sites in
  `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` now use the file-local
  `_sffi_env_get` (over `std.io_runtime.env_get_opt`, a Simple fn, not an extern).
- **Related:** `stage2_inline_env_get_boxed_extern_abi_2026-11-03` (same class, seen in frozen
  stage2 with `std.env`); this record covers the stage3 native codegen occurrence via
  `compiler.common.config.env_get`.

## Symptom
Any inlined `config.env_get` site calls `extern fn rt_env_get(key: text)` and under native
codegen passes the string handle instead of `(ptr, len)`: rcx = text handle, rdx = stale.
The C `rt_env_get(const uint8_t*, uint64_t)` memmoves `len` bytes and AVs.

## Evidence (stage3)
- s3_fable50 F3: AV at `rt_env_get+0x41` (CRT memmove) <- `infer_erased_call_result_records+0x11e`.
  Symbols: `C:/dev/p3new/s3new/syms50.txt`; dump: `C:/dev/p3new/f3/dumps/av_90344.txt`.
- Phase-4 batches q0006/q0010/q0015/q0021/q0023/q0026 (group E) crashed the same way.
- s3_fable51 = s3_fable50 + this source workaround.

## Minimal repro sketch
```
# module a.spl
extern fn rt_env_get(key: text) -> text?
@always_inline
fn get(k: text) -> text?:
    rt_env_get(k)
# module b.spl
use a.{get}
fn main(): print(get("PATH") ?? "")
```
Native-build b: the inlined call in b emits a single handle argument instead of the
`text_extern_abi` (data, len) pair that a same-module call emits.

## Not affected
`function_lowering` / `mir_verify_levels` modules import std `env_get` directly (non-inline
wrapper path) and are fine.

## Sibling sites (plain `env_get(` from `config.env_get` in src/compiler)
- `src/compiler/30.types/type_system/effects.spl` (6 sites)
- `src/compiler/90.tools/leak_check/temp_paths.spl` (1 site)
Not converted (outside 50.mir/_MirLoweringExpr); the root fix in the inliner covers them.

## Guard
`test/01_unit/compiler/50.mir/mir_lowering_expr_no_inline_config_env_get_spec.spl` fails if a
plain `env_get(` reappears in any `_MirLoweringExpr` file.

## Removal condition
Inliner expands `text` extern arguments to `(data, len)` when inlining across module boundaries.

## Root cause (re-scoped 2026-11-07)
Not an inliner defect. The current tree has no cross-module body inliner (the MIR
`ModuleInliner` is per-module, and it preserves the `(ptr, len)` split when it splices a
same-module `@always_inline` wrapper). The one-word call comes from the LLVM backend alias
in `MirToLlvm` (`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`, the
`call_func_name` chain): an importer references the provider `env_get` by its bare name,
and the backend rewrote `env_get` to `@rt_env_get` while forwarding the caller's single
boxed text word. MIR's text-extern split is keyed on `rt_env_get`, so it never applied to
the alias. Result: `rt_env_get(handle, <stale rdx>)` -- exactly the observed rcx/rdx shape,
and it looks inlined because the caller calls `rt_env_get` directly.

## Fix
A one-word `env_get` callee now routes to the boxed entry `rt_env_get_value(i64)` (same
as the existing one-word `rt_env_get` guard; Cranelift already had that guard).
Spec: `test/01_unit/compiler/mir/inline_text_extern_abi_spec.spl` (bare alias with literal
and variable keys -- RED before, GREEN after; plus inlined plain/unsafe wrappers and a
direct call, which keep `(ptr, len)`).

Verification pending: a stage2 rebuilt from this source must be re-run on the stage3 /
phase-4 group E path before the source workarounds are removed.

## Fix (2026-11-13) — spec realigned with the call-authority model
`inline_text_extern_abi_spec` was 3/5 on release: its two "bare env_get" fixtures declare a local
`extern fn env_get`, which MIR lowers with `MirCallOrigin.Foreign`. Since `22f021ced66` ("preserve runtime
authority through lowering and native consumers") `MirToLlvm` applies the runtime alias table
(`call_func_name`, `core_codegen.spl` ~2819) only to Runtime-origin callees; Source and Foreign callees keep
their declared symbol. That closes this defect by construction: an importer's Source `env_get` call can no
longer be renamed to `@rt_env_get` with one boxed word. The spec still asserted the pre-22f routing
(Foreign `env_get` -> `@rt_env_get_value`), which contradicts the authority model, so the SPEC was wrong,
not the fix. The two examples now assert no `@rt_env_get*` rewrite and a one-word `@env_get` call;
`llvm_env_get_local_owner_spec` models the runtime cases with `MirCallOrigin.Runtime` and pins that a
Source `env_get` keeps its callee. Seed: inline_text_extern_abi 5/5, llvm_env_get_local_owner 4/4,
llvm_runtime_call_origin 4/4. Native stage3 / group-E proof is still pending.

## Verification (2026-12-07, `goal-a3-a1-v1`, linux-aarch64)
- Seed T0/SSpec (`--mode=interpreter`):
  - `test/01_unit/compiler/mir/inline_text_extern_abi_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/50.mir/mir_lowering_expr_no_inline_config_env_get_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/backend/llvm_env_get_local_owner_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/backend/llvm_runtime_call_origin_spec.spl`: 4/4 PASS
- Stage-3 ARM64 Linux LLVM `native-build` (`bin/simple` `f900ca27a8`):
  - `compiler.common.config.env_get` probe: `BUILD_EXIT=0`, `GOT=[hello_a3] MISSING=[MISSING]`, `RUN_EXIT=0` (disassembly confirmed `(ptr, len)` expansion via `rt_string_data` + `rt_string_len` -> `rt_env_get`).
  - Cross-module `@always_inline` over `rt_env_get` probe: `BUILD_EXIT=0`, `CUSTOM=[ok_custom]`, `RUN_EXIT=0`.
- Close evidence: `reproducer=test/01_unit/compiler/mir/inline_text_extern_abi_spec.spl`, `prevention=test/01_unit/compiler/backend/llvm_env_get_local_owner_spec.spl`.
