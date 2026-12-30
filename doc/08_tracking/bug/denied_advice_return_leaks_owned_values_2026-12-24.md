# A function left by a denying advice leaks what it owns

**Status:** FIXED (P2, 2026-12-26, `rel100-lane-c28`)

A denied call returns the Err past the releases of the function. After work/rel100-lanec-denyleak-c21f a denied FIELD access leaves through a release block that frees what a `return` at that place frees. Still leaked on a denial: (1) everything, when the denial is at function entry or before a call instruction (no release block there); (2) on a denied field access, what a `return` does not release: the local that would have been the Ok payload, a record lent to a callee, the temporaries of the statement in progress (a record or text built for an argument before the guarded read). No wrong value and no use after free: leak only.

## Evidence

Review 167, programs of ~/.cache/c21f/values4-keep/rev167: leak_call_denied (deny before a call): rt_free calls 3 woven for 3 plain, no free on the denied path; basic (denied field read): 4 for 3. ok_payload_local: 2 for 2, the record that Ok would have returned is not freed on the denial. lend_after: 2 for 2. mid_expression (`h(make(i), s.key)`): the first argument is not freed.

All of these print the right text, also with MALLOC_PERTURB_=165 and SIMPLE_MEM_GUARD_RATE=1.

## Fix (2026-12-26)

Added `src/compiler/50.mir/mir_aop_denial_release.spl` and wired it into `src/compiler/50.mir/mir_aop_injection.spl` and `src/compiler/80.driver/driver_pipeline_aop.spl` to plan and emit denial-exit cleanup for:
- Live `obj_scope_release`, `param_copy_free_check`, top-level `ret_struct_free`/`ret_wrapped_free`, and standalone `rt_rc_release_value`/`rt_array_free`/`rt_string_free`/`rt_string_release_fresh` sites across both call-site and field-access denials;
- Unescaped fresh struct/tuple/string/array births (including proven fresh-returning callees via `aop_fresh_struct_callees_v1`) covering `ok_payload_local`, `lend_after`, and `mid_expression` temporaries while skipping already-released, already-escaped (`lend_before`/global), entry-index-0, and `defer`-cleanup locals.

Verified natively with `-Wl,--wrap=rt_free` exact free counting under `MALLOC_PERTURB_=165` in `test/01_unit/compiler/mir/aop_denied_advice_leak_prevention_spec.spl` (6/6 PASS) and `test/01_unit/compiler/mir/aop_after_error_paths_prevention_spec.spl` (5/5 PASS).
