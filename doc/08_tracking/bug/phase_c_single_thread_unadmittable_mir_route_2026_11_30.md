# Phase C cannot select its existing monitored single-unit mode

Bug: `phase_c_single_thread_unadmittable_mir_route_2026_11_30` (P1).
Status: FIXED — verified via SSpec and shell contract suites (phase_c_single_unit_diagnostic_spec.spl 2/2 PASS, worker_hir_profile_v1_spec.spl 53/53 PASS, bootstrap_phase_c_single_unit_diagnostic_test.shs PASS, bootstrap_phase_c_small_host_single_unit_test.shs PASS).

Run 46342268925 / job 141596453353, source
`228bc0c873f1315fa2fb853075a39b8ca28fb87c`, reached strict Stage2 tests.
The normal host fit reduced two requested workers to one. Phase C consequently
selected the two-pass route, explicit MIR sharding and eight shards. Windows
frontend policy supplied a 3000000 KiB tree share. The CLI's 4281-module closure
priced its MIR worker at 26424115 KiB; the runner's 538 modules hit the 9000000
KiB floor. Both correctly refused before linking. These are memory-admission
refusals, not observed OOM, crashes or source compilation errors. The runner
estimate plus coordinator fits the observed free RAM but not the declared
tree share; the CLI estimate exceeds both. The earlier lost 541 matrix cause
remains unknown.

The compiler already supports explicit `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1`
with one per-file unit worker, HIR enabled, complete closure and sealed-ledger
linking. That predicate can admit one despite an initial pool refusal; it does
**not** prove static memory fit. Live spawn/commit reserve and the original RSS
watchdog remain the memory authorities. Phase C previously stripped this selector
and unconditionally required two workers and the corresponding two-worker floor.

The prepared change exposes this only through an explicit diagnostic selector,
requires retained historical MIR-refusal evidence, rejects contradictory route,
cache, child-role and memory-enforcement selectors, and records static fit as
unproven. Normal defaults, memory estimates, actual cap/reserve, full inventory,
strict matrix gates and all-PASS sealed-ledger requirements remain in force.
The new selector is bound in cache identity; the HIR-only worker profile knows
the key but rejects its active value, preserving the per-file role boundary.

This is **preparation only**, with no native execution or dispatch authorized.
The focused shell fixture is a command/environment/guard test with explicit
resource-probe doubles, not native admission or memory-fit evidence. Its first
attempt exited **124 at 180 seconds**, despite a marker printed before EXIT
cleanup. That result is a failure. The owned temp directory remained with empty
directories; no matching fixture roots were observed afterward, but complete
terminal descendant lineage was not established. The last negative log was
written at 05:46:11Z and cleanup changed the temp directory at 05:48:02Z.
This suggests assertion/launcher/finalization overhead, not a proved compiler
failure or a fully isolated timeout cause. The bounded second harness attempt
uses builtin assertions, leaves the real production environment launcher intact,
cleans up before its marker and records the complete Windows Job outcome at the
same 180-second limit. Iteration 2 passed in **141.2742059 seconds**, with a
canonical Windows Job receipt reporting `complete`, `child-exit`, raw/native
exit 0, `wait-job`, no terminated remnants and cleanup not needed. The log
records the actual environment probe and owned cleanup before its marker.
This is a harness result only; the first timeout remains preserved.

The changed Simple profile spec is **UNRUN** because no qualified
full test runtime is available. A future compiler/test must use the changed
source identity, not the previous `5e7ebf...` binary.

The managed PhaseC Stage3 route is distinct from the strict Stage4 Windows
archive-projection gap. This diagnostic cannot substitute for formal P4 capsule
qualification or imply that a full CLI links successfully.

External evidence: `C:/dev/phase4-checker-evidence/msvc-retention-20261130/native-228bc0c/`
and `C:/dev/phase4-checker-evidence/phase-c-single-unit-20261130/`.
