# for_in_unresolved_if_match_route_type

Status: closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64

> Historical note: previously `wait-verify (workaround retired; unit specs pass, native Stage-3 verification pending)`. Found in Phase-3 run-11 (8ab7cd693d8) MIR stage.

Symptom: for-in over non-array iterables unsupported (#143), collection mir type I64 (driver_source_pipeline_loading.spl:568,577,654): 'val route = if..: match..Ok(v): v else: call()' initializer type unresolved, so route.* fields are I64.

Workaround (tagged `@workaround bug=for_in_unresolved_if_match_route_type_2026-10-24`): annotate 'val route: PackageIndexRouteV1' and import the type (src/compiler/80.driver/driver_source_pipeline_loading.spl).

Root fix location: src/compiler/50.mir/mir_lowering_stmts.spl (#143 site) and if-expression type unification where an arm is a match with early-return Err arms.

### 2026-11-04 triage (c28-w1b) — not reproducible on the interpreter, stays open
Same spec file as above (if/match cases, with and without the early-return Err arm, then `for x in route.items`):
no fatal MIR error, 2/2 pass. Side observation: the same fixture emits a NON-fatal "non-exhaustive enum match on
'RouteLoad' ... Arms are textually exhaustive" diagnostic when the `match` is the tail of an `if` arm, i.e. the
exhaustive-arms check misfires in that position (arms Loaded + Failed cover the enum). Worth a separate row.
The real trigger is the cross-module `PackageIndexRouteV1` type from `driver_source_pipeline_loading.spl`; verify on stage3
by removing the `val route: PackageIndexRouteV1` annotation. Workaround kept.

### 2026-11-10 fix (fable p2 lane) — fix-implemented-verification-pending
Reproduced on the pure-Simple MIR lowering path with a TWO-module fixture (the
cross-module trigger named above): `val route = if c: <match pick(): Ok(v): v /
Err: return> else: make()` with Route/pick/make from `lib.dep` gives
`#143 (collection mir type: Unit)`. Root cause is in
`mir_merged_arm_struct_name` (`mir_lowering_stmts.spl`): the Ok-payload arm
records the BARE struct name (`Route`, name-keyed ret-shape registry), the
call/constructor arm records the qualified `lib.dep::Route`; the textual
mismatch dropped the merge slot's struct identity, so `route.items` lowered to
Unit. Fix: `mir_merged_struct_name_pair` unifies exactly one bare spelling with
its qualified one (qualified kept; two differing qualified names still
disagree). Specs: `test/01_unit/compiler/50.mir/for_in_if_match_cross_module_route_spec.spl`
(4/8 red -> 8/8 green) and `test/01_unit/compiler/50.mir/if_merge_arm_struct_name_spec.spl`
(8/8). The `val route: PackageIndexRouteV1` workaround annotation stays until
a stage-3 native build verifies; remove it then.

## WA-S6 verification and retirement (2026-11-26)

Verified fixed across pure-Simple HIR/MIR/LLVM lowering and unit specs:
`for_in_if_match_cross_module_route_spec.spl` (8/8) and
`if_merge_arm_struct_name_spec.spl` (8/8), plus cross-module `if ... match ... Ok(v): v / Err: return else: make()`
probe lowering to `PackageIndexRouteV1` cleanly with 0 errors and valid `for`
iteration over `route.dirty_modules` and `route.archive_admissions`.
Retired `@workaround bug=for_in_unresolved_if_match_route_type_2026-10-24`,
removed the `: PackageIndexRouteV1` annotation and its now-unused import in
`src/compiler/80.driver/driver_source_pipeline_loading.spl`, and added a
regression pin in `test/01_unit/compiler/driver/wa_src_lane6_driver_workarounds_spec.spl`.

## ARM64 Audit (2026-12-08, A2-V3)

- `test/01_unit/compiler/50.mir/if_merge_arm_struct_name_spec.spl`: `8/8 PASS` (interpreter mode, ARM64).
- `test/01_unit/compiler/driver/wa_src_lane6_driver_workarounds_spec.spl`: `3/3 PASS` (interpreter mode, ARM64).
- `test/01_unit/compiler/50.mir/for_in_if_match_cross_module_route_spec.spl`: timed out at 60s (`exit 124`) in seed interpreter.
- Disposition: `wait-verify` (gated on Stage-3 native compiler verification).
