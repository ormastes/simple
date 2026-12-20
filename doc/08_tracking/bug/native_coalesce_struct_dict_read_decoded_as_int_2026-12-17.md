# `d[k] ?? default` on a struct-valued Dict decodes the hit as an int (P1, closed)

Status: CLOSED (P1)

## Facts
- `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, `NullCoalesce` lowering: the result type comes
  from the `??` annotation, which the flat native path often lacks, or from
  `option_inner_hir_type_for_local`. A struct-valued `d[k]` read binds the bare record `V`, not `V?`. So no
  inner type was found, the merge stayed the erased `i64`, and the present arm ran
  `decode_runtime_value(left, i64)`. That emits `rt_value_as_int_wide` on the record handle.
- Native repro, built by the Windows P4 debug compiler (`simple-debug-nostage4.exe`):
  `val existing = d["a"]` then `existing ?? mk("x", 9)` on a `Dict<text, Scheme>` is compiled to
  `rt_dict_get`, `rt_is_some`, `rt_unwrap_or_self` and `rt_value_as_int_wide`. It segfaults reading `0x8`.
  Plain `d[k]`, `keys()` loops, field Dicts and `pop()` of a struct array all pass.
- Impact: the P5 debug CLI (built by P4 from lane source before `699e4dde4f3`) segfaulted on any file that does
  `use std.spec`. lldb showed a null deref in `Substitution.apply` <- `HmInferContext.apply_subst` <- `resolve`
  <- `_append_scheme_free_vars`, because `HmInferContext.env_set` (`type_infer/context.spl`) stored
  `existing ?? scheme` into the env trail, and `env_unwind` restored a garbage `TypeScheme`.
- `699e4dde4f3` (2026-12-16) rewrote `env_set` / `env_unwind` to typed statement-form reads, which avoids this
  call site only. The same note exists for `!` at `src/compiler/80.driver/driver_pipeline_lowering.spl:852`.

## Fix
- When no Option inner type is found and the left operand's declared type is a bare `Named` record, use it as
  the payload. The existing struct arm then sets the record result type and the layout name, so the present arm
  passes the handle through.
- Prevention spec: `test/01_unit/compiler/mir/coalesce_struct_dict_read_decode_spec.spl` checks that the
  `null_coalesce_left` block has no `rt_value_as_int_wide` for local and field Dict reads.

## Related
- `native_dict_get_bool_coalesce_decoded_as_int_2026-11-16`: the same hole for `d.get(k) ?? false`.
- `c34_coalesce_record_owner_loss_2026-10-11`: record owner loss through `??`.

## Windows Verification (2026-12-18)
- Rebuilt Windows `P5` debug CLI (`phased-selfhost/p5-debug-20261216/bin/simple-debug.exe`, `sha256: 7B0E838EF6651F24043456219CF264E7F37598CCD6E3CEF9BCF374FE53005591`) native verification:
  - Native probe `build/probe_coalesce/main.spl` -> `probe.exe` (`NATIVE_BUILD_RC=0`): printed `l_hit=alpha:11 l_miss=fallback:99 f_hit=alpha:11 f_miss=fallback:99`, `PROBE_RUN_RC=0`, `llvm-objdump -dr`: `0` `rt_value_as_int_wide` calls in `local_read`/`field_read`.
  - Standalone `ds_p5.exe` (native-built by `P5`): printed `c1=a, c2=2, c3=2, c4=1, c7=p, c8=a, c9=a` with `0` `rt_value_as_int_wide` calls in `Ctx.env_set` via `llvm-objdump` (pre-fix `P4` `ds.exe` crashed at `c8`; the subsequent `case5_unwind_restore` crash in the standalone `build/dictstruct/main.spl` harness is an unrelated `Array.pop()` Option-unwrap bug).
- Reproducer & prevention specs (`simple-local-20261205-lazyjit-beta.exe test --mode=interpreter`; both exceeded the 900s debug-interpreter budget on unoptimized `P5` due to in-process `HirLowering`/`MirLowering`):
  - `test/01_unit/compiler/mir/coalesce_struct_dict_read_repro_spec.spl`: 3/3 PASS.
  - `test/01_unit/compiler/mir/coalesce_struct_dict_read_decode_spec.spl`: 1/1 PASS.
