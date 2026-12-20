# rc.76 bootstrap compat: `.len()` on a borrowed `&mut [u8]` (2026-12-13)

Status: workaround in place; remove when the condition below holds.

## Constraint

Compiler fix `dab7e4ddffb` ("fix(mir): route .len() on a borrowed &[T] /
&mut [T] to rt_array_len") is not in the published bootstrap compilers
(rc-1.0.0-rc.76 Linux, rc.74 used by GitHub Cycle A). Those compilers fail MIR
lowering fatally on `out.len()` where `out: &mut [u8]`:

```
unresolved method call: len route=runtime-fallback ... receiver_has_type=false
```

so any build of the `release/1.0.0` tip from a published RC stopped at
`src/lib/common/cache_host_authority_v1.spl:177:76` and `:303:76`.

## Sites

Scan of `src/**/*.spl` (excluding `src/compiler_rust/**`) for `.len()` on a
binding typed `&[T]` / `&mut [T]` / `&text`: only the two wrappers below.
The other `&mut [u8]` declarations are extern parameters (`upx_get_path`,
`spl_wffi_call_i64_into_bytes`) whose callers pass plain `[u8]` locals.

- `cache_host_pread_receipt_v1` — `src/lib/common/cache_host_authority_v1.spl`
- `cache_host_pread_sealed_v2` — same file

Both now take the capacity through `_cache_host_bytes_capacity_v1(bytes: [u8])`,
whose `bytes.len()` lowers to `rt_array_len` on old and new compilers alike, and
forward the pread through `_cache_host_pread_raw_v1(handle, offset, buf: [u8], capacity)`
so rc-1.0.0-rc.76's `MirCallOrigin.Foreign` borrow checker does not reject
`&mut out` passed to `extern fn rt_cache_host_pread_receipt_v1`.

Runtime behavior during the bootstrap-compat window:
- **Compiled native Stage-3b+ (`P3b`/`P4` containing `1e2780a2cc8`):**
  `byte_array_data_ptr_arg_indices` lowers `buf: [u8]` to `rt_array_data_ptr(buf)`
  (`uint8_t*`), mutating `out: &mut [u8]` in place and returning the verified byte count.
  (Pre-`1e2780a2cc8` Stage-2 producers such as `rc.76` do not run `cache_host_pread_receipt_v1`
  during Stage-3a -> Stage-3b bootstrap.)
- **Rust-seed interpreter (`rt_is_interpreter_runtime() == true`):**
  `_cache_host_pread_raw_v1` fails closed with `-1` instead of invoking
  `rt_cache_host_pread_receipt_v1` with a bare `[u8]` (which the pre-built seed's
  `cache_host.rs` bridge would reject with `CompileError::semantic`).

## Removal condition

Once an RC that contains `dab7e4ddffb`, the foreign short-borrow fix, and
`fa97ebcaa21` (`runtime_package_chmod.c` in core-C source lists) is published
and is the bootstrap compiler for every lane (Linux, Windows, Cycle A), restore
`out.len()` and `out: &mut [u8]` on `rt_cache_host_pread_receipt_v1` at both
sites, delete `_cache_host_bytes_capacity_v1`, `_cache_host_pread_raw_v1`, and
the `rt_is_interpreter_runtime` guard, and remove both the `__attribute__((weak))`
and `_MSC_VER` `/alternatename` `rt_package_chmod` fallbacks from
`src/runtime/runtime_core_host_services.c`
(along with its row in `scripts/check/runtime_symbol_lane_divergence_baseline.txt`).
The regression specs `test/01_unit/compiler/mir/borrowed_array_param_len_lowering_spec.spl`
and `test/01_unit/compiler/backend/runtime_source_list_completeness_spec.spl`
keep the compiler-side and runtime-list fixes pinned.

## Related `rc.75` / `rc.76` C link compat (`rt_package_chmod`)

Commit `fa97ebcaa21` moved `rt_package_chmod` out of
`src/runtime/runtime_core_host_services.c` into `src/runtime/runtime_package_chmod.c`
and added `"runtime_package_chmod"` to `runtime_core_c_sources_v1()`. Because
`rc-1.0.0-rc.75` and `rc-1.0.0-rc.76` (built prior to `fa97ebcaa21`) compile
`runtime_core_host_services.c` without `runtime_package_chmod.c`, Stage 3->4 linking
failed with `undefined symbol: rt_package_chmod`. Keeping a byte-identical
weak fallback in `src/runtime/runtime_core_host_services.c` — COFF
`#pragma comment(linker, "/alternatename:rt_package_chmod=core_c_weak_package_chmod_v1")`
under `_MSC_VER`, and `__attribute__((weak))` elsewhere (guarded by
`!defined(SIMPLE_RUNTIME_PACKAGE_CHMOD_OWNER)`) — resolves `rc.75`/`rc.76`
links while letting `runtime_package_chmod.c` win as the strong definition on all
post-`fa97ebcaa21` builds.

## Related `rc.75` / `rc.76` Stage-4 Interpreter `Dict<text, i64>.get` Compat

Four `src/compiler/70.backend/backend/` modules carried `Dict<text, i64>.get(key)`
followed by `.is_none()` / `.is_some()` / `.unwrap()`: `interpreter_calls.spl`
(`_builtin_tag_map.get`, pre-`dec19f1f8022`), `interpreter_run_abi.spl`
(`_interp_text_handle_map.get` / `_io_rt_arity_map.get` from `dec19f1f8022`, and
`_vk_interp_sym_cache.get` from `c517bdb79323`), `jit_interpreter.spl`
(`jit_ret_kinds.get` from `dec19f1f8022`), and `interpreter_linked_sffi.spl`
(`_linked_symbol_addrs.get` from `9527bdb93725`). Pre-2026-12-04 bootstrap
producers (`rc-1.0.0-rc.75`, `rc-1.0.0-rc.76`) predate
`native_option_method_ignores_dict_get_presence_bit_2026-12-04` and miscompile
Option methods on scalar `Dict<text, i64>.get`: stored integer `3` (`"print"` in
`_builtin_tag_map`, `rt_ptr_write_u8`/`i32`/`i64` arity `3` in `_io_rt_arity_map`,
and `"bool"` `ret_kind == 3` in `_ret_type_kind_code`) collides with `RT_NIL == 3`
so `.is_none()` returns true (`function 'print' not found`), while other positive
codes double-decode via `rt_value_as_int_wide` (`>> 3`, turning `"env_set" = 16`
into `BuiltinTag.Panic`). Replacing `.get(...)` + `.is_none()`/`.is_some()`/`.unwrap()`
with `.contains_key(...)` plus `[...]` across those four leaf modules keeps Stage 4
interpreter dispatch working under `rc.75` / `rc.76`. Remove once `rc.77+`
(post-2026-12-04) is the minimum producer; pinned by
`test/01_unit/compiler/backend/interpreter_bootstrap_dict_i64_compat_spec.spl`.

### Follow-up `30.types` & `20.hir` Stage-4 `rc.75` `env_unwind`/`env_set`/`.get()`/`.pop()` Compat

Stage-4 binaries built with pre-2026-12-05 `rc.75` also crashed (`0xC0000005` in `HmInferContext._append_scheme_free_vars`) when typechecking modules with shadowed/rewound env trails (such as `lib.nogc_sync_mut.io.process_ops`):
1. `HmInferContext.env_unwind` (`src/compiler/30.types/type_infer/context.spl`): `array.pop()` returns `Option<T>` (`RtEnum*`), so `val had = self.env_trail_had.pop(); if had:` always evaluated `rt_is_some(Some(false)) == true` and stored `Some(prev)` into `self.env[name]` as a `TypeScheme*`.
2. `HmInferContext.env_set` (`src/compiler/30.types/type_infer/context.spl`): unannotated `val existing = self.env[name]` over `TypeEnvironment = {text: TypeScheme}` defaulted to `i64` in MIR, so `existing ?? scheme` shifted the `TypeScheme*` pointer via `rt_value_as_int_wide` before pushing onto `self.env_trail_prev`.
3. Replacing `.get(...)`, `env[...] ?? ...`, and bare value-capturing `.pop()` with `.contains_key(...)` + typed `[...]` and `[len - 1]` + `.pop()` across `30.types` (`context.spl`, `inference_control.spl`, `inference_expr_calls.spl`, `inference_expr_ops.spl`, `unit_registry.spl`, `effects.spl`) and `20.hir/hir_lowering/hir_phase_profile.spl` eliminates the Stage-4 crash under `rc.75`.

## 2026-12-14 Plan 8 Verification Receipt

Appended by Plan 8 Wave 2/7 (`P8-W2` PR `#17227`):

- **Observed `rc.75` (`P3-llvm-aot`) producer boundary:**
  - Direct `native-build` probes using `build/rc-qualified/rc75/simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe` confirmed that `rc.75` compiles `src/lib/nogc_sync_mut/ptr/{weak,lease,pin}.spl` cleanly while its compiled-in MIR checker still rejects `@no_gc(strict)` helpers using `values[0]` indexing, `ClosureCreate`, or `to_text()`.
  - `TODO 1142` (`verified_cas_short_borrow_non_escape_spec.spl`) and `strict_preflight_native_gate_spec.spl` pass against the source-tree compiler updates via `P1`/`P3` checks, whereas the prebuilt `rc.75` binary preserves the old MIR check behavior until rebuilt from post-fix sources.
- **Baseline retention decision:**
  - Retain this bootstrap compatibility workaround (`values.len()`, indexed element checks, and weak `rt_package_chmod` fallback) until the published minimum bootstrap producer baseline exceeds `rc.75`/`rc.76` and a fresh admitted `P3`/`P4` compiler binary is qualified.
