# native_dict_get_text_if_val_double_decode_2026-11-06

**Status:** closed (P1) — verified 2026-12-14 on `simple-bootstrap-1.0.0-rc.74-linux-aarch64`

## Symptom
Native (stage3) `val f = d.get(k); if val sn = f:` on a `Dict<K, text>` gave a
wild `sn`; `sn != ""` faulted in `rt_text_eq_any` (p4 q0025 AV in
`note_container_elem_type`). #7168 rewrote that one call site to `?? ""`.

## Root cause
`lower_dict_runtime_read(..., as_option=true)` decodes a text hit with
`rt_interp_cstr` (flat nil 3 preserved on a miss) but records the local's HIR
type as `Optional(Str)`. `decode_present_collection`'s `Str` arm then treated it
as an undecoded option and ran `rt_unwrap_or_self` + `rt_interp_cstr` again on
the `char*`.

## Fix
`MirLowering.decoded_text_option_locals` marker: set at the dict read, copied
through `val`/`var` bindings and assignment (cleared on reassignment from an
unmarked value), reset per function, released with the transient owner roots.
The present edge copies a marked local instead of decoding it again.

## Tests
- `test/01_unit/compiler/50.mir/dict_get_text_if_val_single_decode_spec.spl`
  (source pins + hit/miss of bound, direct and reassigned if-val).
- Sibling class: `scripts/check/check-class-field-dict-bracket-read.shs`.

## Verify (closed 2026-12-14)
- Fix commit `1932ab5bba` is an ancestor of RC commit `da3618d33f`.
- Zero `@workaround.*native_dict_get_text_if_val` markers remain in `src/`.
- Native `rc-74` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) LLVM `--entry-closure` build and run of `dict_get_ifval_probe.spl` PASSED: build `exit=0` (77.95s, peak RSS 825188 KB), run `exit=0` (0.00s, peak RSS 1124 KB), stdout: `hit:Point`, `bound:Point`, `miss:ok`, `reassigned:Plain`, `DICT_GET_IFVAL_OK`.
- `reproducer=test/01_unit/compiler/50.mir/dict_get_text_if_val_single_decode_spec.spl` (`--mode=interpreter`): 7/7 PASS.
- `prevention=test/01_unit/compiler/50.mir/dict_get_text_if_val_reassignment_prevention_spec.spl` (`--mode=interpreter`): 4/4 PASS.
- Note: `scripts/check/check-class-field-dict-bracket-read.shs` exited 1 (358 reads across 173 fields vs baseline 237), tracking the separate `Dict<K, [V]>` array-valued class-field bracket-read ratchet.
