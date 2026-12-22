# `text.parse_i64()` binds an unimported free function, and an array `.slice(n)` becomes a text slice, in the Stage 2 compiler

- **Id:** text_parse_i64_method_binds_free_fn_in_stage2_2026-12-01
- **Severity:** P2 (silent wrong value in at least 16 compiled functions; no
  diagnostic) — **Status:** open (owner: the Phase 1 compiler that builds
  Stage 2, `producer=rust-seed` in the bootstrap log; likely the same class
  as `llvm_suffix_match_fallback_binds_untyped_receiver_to_user_method_2026-11-08.md`)
- **Observed:** 2026-12-01, Linux aarch64, perf wave Lane G
- **Root cause of:**
  `spl_fp_memo_parse_fails_only_in_stage2_compiler_2026-11-30.md`

## Evidence

Stage 2 `0bfcd401ef8eb1af` (from `45458dd2dc1`, `--mode=dynload`,
`--runtime-bundle core-c-bootstrap`). Call targets from `objdump -d`,
bounded by the next symbol:

```
compiler__driver__driver_build__spl_tree_fp_memo_v1___spl_fp_decimal_v1
    bl lib__common__text__parse_i64      <- free fn, text -> i64 (-1 on failure)
    (no rt_string_parse_int)
```

The source is `val parsed = digits.parse_i64()` followed by
`parsed.is_none()`, `parsed!` and `"{parsed!}" != digits`. The builtin
returns `i64?` (`rt_string_parse_int`). The free function
`fn parse_i64(s: text) -> i64` in `src/lib/common/text.spl:5` returns a
bare i64. The memo module does not import `std.common.text`.

In the same binary, `spl_fp_memo_parse_v1` lowers `lines.slice(4)`, where
`lines = content.split("\n")`, to `rt_slice_text_bytes` (a text slice). It
never calls `rt_slice`.

A native probe built BY this Stage 2 from the same module source
(`--mode one-binary`) calls `rt_string_parse_int` and `rt_slice`, and
round-trips `1796082837895895368` exactly. That holds even when the probe
imports `std.common.text.{trim}`, so the free `parse_i64` is co-compiled
(`slice4 len=2`, `_spl_fp_decimal_v1` -> `rt_string_parse_int`). The defect
is therefore in the Phase 1 compiler that compiles Stage 2
(`producer=rust-seed` in the bootstrap log), not in Stage 2's own resolver,
and not in large-integer handling.

## Scope: 16 functions call the free `parse_i64` in Stage 2

```
compiler.backend.backend.runtime_compiler._runtime_posix_cache_keep_v1
compiler.backend.backend.runtime_compiler._runtime_posix_cache_min_age_s_v1
compiler.common.cache.reverse_reference_key.reverse_reference_parse_nat_token_v1
compiler.common.cache.reverse_reference_key.reverse_reference_parse_text_token_v1
compiler.driver.cache.native_noop_admission.native_noop_admit_v1   (worked around)
compiler.driver.cache.reverse_reference_receipt.reverse_reference_decimal_prefix_v1
compiler.driver.cache.reverse_reference_receipt._reverse_reference_receipt_decode_verified_v1
compiler.driver.cache.runtime_std_authority_receipt.runtime_std_authority_receipt_decode_v2
compiler.driver.driver_build.spl_tree_fp_memo_v1._spl_fp_decimal_v1   (worked around)
compiler.driver.smf_group_object_adapter.group_object_coff_name   (worked around)
compiler.mir._MirLoweringExpr.expr_dispatch.MirLowering.emit_unit_range_check_by_name_v1 (x2)
lib.nogc_sync_mut.io.disk_admission.disk_admission_reserve_bytes
lib.scv.compile_snapshot_retention_v1.scv_compile_snapshot_{last_use,max_keep,min_age,recover}_v1
```

`reverse_reference_decimal_prefix_v1` uses the same idiom as the memo,
`parse_i64()` then `is_none()` and a round trip. In this binary it calls the
free function and does not import `std.common.text`. Callers that treat the
result as a plain i64 may work by accident; Option-shaped callers get wrong
answers, with no diagnostic.

Reproduce: `objdump -d --no-show-raw-insn <stage2> | awk '/^[0-9a-f]+ <.*>:$/{fn=$2} /bl\s.*<lib__common__text__parse_i64>/{print fn}' | sort -u`

## Fix direction (not done here)

Stage 2's own resolver is cleared by the co-compile probe above, so
`resolve_strategies.spl` is not the place to change. The likely mechanism
is the seed LLVM suffix-match fallback
(`llvm_suffix_match_fallback_binds_untyped_receiver_to_user_method_2026-11-08.md`,
fix verification pending; see also
`native_primitive_to_i64_ufcs_collision_2026-07-24.md`): a name-dispatched
call whose receiver type was lost is bound by leaf name and arity across the
whole link closure, and `parse_i64` has exactly one free definition there.
That is unconfirmed: reduce it on the Phase 1 compiler with a two-module
program that co-compiles `std.common.text` and calls `x.parse_i64()` on a
`text` parameter.

For `.slice(4)`, only the lowering was observed (`rt_slice_text_bytes` where
the probe emits `rt_slice`); its runtime effect on a `[text]` value was not
isolated. It is the same symptom family: the element type of the
`text.split()` result is not known at lowering.

After the Phase 1 fix, re-run the objdump census above on a fresh Stage 2.
It should list no callers outside modules that define or import a free
`parse_i64`.

## Workaround in place

`spl_tree_fp_memo_v1.spl` parses decimals with a `byte_at` loop and walks
rows by index (`# ponytail:` notes cite this record).
